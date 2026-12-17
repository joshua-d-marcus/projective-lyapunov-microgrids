# Clean environment for regenerating the manuscript's numbers and figures
# (GitHub issue #11).  Python packages are pinned in requirements.lock.
#
#   docker build -t plm-reproduce .
#   docker run --rm -v "$PWD/results/reproduce:/work/results/reproduce" plm-reproduce
#
# The base image is pinned by tag to the CPython release the lock file was
# recorded with.  For a byte-stable base, replace the tag with its digest
# (docker buildx imagetools inspect python:3.13.18-slim).
FROM python:3.13.18-slim

ENV PYTHONDONTWRITEBYTECODE=1 \
    PIP_NO_CACHE_DIR=1 \
    PIP_DISABLE_PIP_VERSION_CHECK=1 \
    MPLBACKEND=Agg

RUN useradd --create-home --uid 1000 repro
WORKDIR /work

COPY requirements.lock ./
RUN pip install --no-deps --only-binary=:all: -r requirements.lock && pip check

COPY --chown=repro:repro scripts ./scripts
COPY --chown=repro:repro tests ./tests
COPY --chown=repro:repro examples ./examples
COPY --chown=repro:repro paper/marcus_2026_projective_lyapunov_microgrids.tex ./paper/
COPY --chown=repro:repro results/sos_deg4 ./results/sos_deg4
COPY --chown=repro:repro results/family_sweep ./results/family_sweep

RUN mkdir -p results/reproduce && chown -R repro:repro /work

USER repro
CMD ["python", "scripts/reproduce_all.py"]
