#!/usr/bin/env node
// Registers the GitHub App in one click and prints its id. Run this where you have a browser.
//
//   node policy/register.mjs <organization> <public URL of the server> [command that stores the credentials]
//
// The command receives the credentials as JSON on its standard input. They are never printed.
import { execFileSync } from 'node:child_process';
import { randomBytes } from 'node:crypto';
import { createServer } from 'node:http';

const [organization, url, ...store] = process.argv.slice(2);
if (!organization || !url || store.length === 0) {
  console.error("usage: node policy/register.mjs <organization> <https://server> <command that stores the credentials>");
  process.exit(2);
}
const port = 8414, state = randomBytes(16).toString('hex');
const manifest = {
  name: 'Provably Harmless',
  url: 'https://github.com/bob-collective/provably-harmless',
  hook_attributes: { url: new URL('/webhook', url).href },
  redirect_url: `http://127.0.0.1:${port}/done`,
  description: 'Checks Rust code against your privacy policy and terms of service, with proofs.',
  public: false,
  default_permissions: { checks: 'write', contents: 'read', metadata: 'read', pull_requests: 'read' },
  default_events: ['pull_request', 'push', 'check_run'],
};
const escape = (s) => s.replace(/[&<>"]/g, (c) => `&#${c.charCodeAt(0)};`);
const server = createServer(async (req, res) => {
  const { pathname, searchParams } = new URL(req.url, `http://127.0.0.1:${port}`);
  res.setHeader('content-type', 'text/html; charset=utf-8');
  if (pathname !== '/done') {
    const action = `https://github.com/organizations/${encodeURIComponent(organization)}/settings/apps/new?state=${state}`;
    return res.end(`<form method="post" action="${escape(action)}"><input type="hidden" name="manifest" value="${escape(JSON.stringify(manifest))}"><button>Register Provably Harmless for ${escape(organization)}</button></form>`);
  }
  if (searchParams.get('state') !== state) return res.writeHead(400).end('This request did not start here.');
  const response = await fetch(`https://api.github.com/app-manifests/${encodeURIComponent(searchParams.get('code'))}/conversions`, { method: 'POST', headers: { accept: 'application/vnd.github+json' } });
  if (!response.ok) return res.writeHead(502).end(`GitHub answered ${response.status}.`);
  const { id, slug, html_url, pem, webhook_secret } = await response.json();
  execFileSync(store[0], store.slice(1), { input: JSON.stringify({ id, pem, webhook_secret }), stdio: ['pipe', 'ignore', 'inherit'] });
  res.end(`Registered. <a href="${escape(html_url)}/installations/new">Choose the repositories it may check</a>.`);
  console.log(`Registered ${slug} with id ${id}. The credentials went to ${store[0]}. Install it at ${html_url}/installations/new`);
  server.close();
});
server.listen(port, '127.0.0.1', () => console.log(`Open http://127.0.0.1:${port} and press the button.`));
