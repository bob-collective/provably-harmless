FROM rust:1.85.1-bookworm AS compiler
RUN rustup target add wasm32-unknown-unknown && mv "$(rustc --print sysroot)" /rust

FROM node:26-trixie
COPY --from=compiler /rust /rust
