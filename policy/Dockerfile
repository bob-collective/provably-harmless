# Everything a check needs, built in advance, so that no stage installs anything.
FROM node:26-trixie AS node

FROM debian:trixie
RUN apt-get update && apt-get install -y --no-install-recommends build-essential ca-certificates clang cmake curl git libclang-dev libpq-dev libssl-dev perl pkg-config protobuf-compiler unzip zstd && rm -rf /var/lib/apt/lists/*
COPY --from=node /usr/local/bin/node /usr/local/bin/node
ENV RUSTUP_HOME=/opt/rustup CARGO_HOME=/opt/cargo ELAN_HOME=/opt/elan
ENV PATH=/opt/cargo/bin:/opt/elan/bin:/usr/local/bin:/usr/bin:/bin
COPY lean-toolchain lakefile.toml lake-manifest.json /opt/harmless/
COPY ProvablyHarmless /opt/harmless/ProvablyHarmless
COPY policy /opt/harmless/policy
WORKDIR /opt/harmless
RUN curl -sSfL https://static.rust-lang.org/rustup/dist/x86_64-unknown-linux-gnu/rustup-init -o /tmp/rustup-init \
 && chmod +x /tmp/rustup-init && /tmp/rustup-init -y --no-modify-path --profile minimal --default-toolchain none && rm /tmp/rustup-init \
 && cd policy/extract && cargo build --release --locked && rm -rf target/release/build target/release/deps target/release/incremental
RUN curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --no-modify-path --default-toolchain none \
 && lake build ProvablyHarmless.Policy
USER 10001
ENV HARMLESS_STAGED=1 HARMLESS_WORK=/work CARGO_HOME=/work/cargo HOME=/tmp
ENTRYPOINT ["node", "/opt/harmless/policy/harmless.mjs"]
