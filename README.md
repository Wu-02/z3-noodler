# Z3-Noodler-C

This repository implements the solver described in **Taming Cyclic Dependencies
in Stabilization-Based String Constraint Solving**. It extends
[Z3-Noodler](https://github.com/VeriFIT/z3-noodler), an SMT solver for string
constraints based on Z3 and the [Mata](https://github.com/VeriFIT/mata) automata
library.

In the evaluation artifact, this solver is named **Z3-Noodler-Mod** and its
executable is `z3-noodler-mod`. The executable named `z3-noodler` is the upstream
baseline used for comparison.

## Artifact evaluation

Download `tacas27-artifact.zip` from
[Zenodo (DOI: 10.5281/zenodo.23492366)](https://doi.org/10.5281/zenodo.23492366).
The archive contains prebuilt solvers, benchmark inputs, evaluation scripts,
and result-reporting tools for the experiments in Section 5 of the paper.

### Run in the TACAS VM

Use the official [TACAS 2026 x86-64 VirtualBox VM](https://doi.org/10.5281/zenodo.17171929),
which runs Ubuntu 25.04 with Python 3.13. We recommend this setup because the
artifact's Docker configuration has cgroup compatibility and privilege
requirements that depend on the host.

Choose the number of parallel instances with `--threads`. Each instance uses
one logical CPU and has an 8 GB memory limit and a 120-second CPU-time limit.
For `--threads 2`, we successfully tested a VM with two virtual CPUs and
20 GiB of memory. Configure these resources before
starting the VM, and leave enough memory for the host operating system.

Copy the archive into the VM and run:

```sh
unzip tacas27-artifact.zip
cd tacas27-artifact
sudo ./run.sh --install-only
sudo apt-get install -y --no-install-recommends libsystemd-dev
sudo .runtime/venv/bin/python -m pip install 'pystemd==0.15.3' 'lxml==6.1.3' 'psutil==7.2.2'
sudo env DBUS_SESSION_BUS_ADDRESS=unix:path=/run/dbus/system_bus_socket \
  ./run.sh --smoke-test --threads 2
```

The default sudo password is `tacas`. Installing the additional systemd and Python
packages requires Internet access; the experiments themselves run offline.

The smoke test evaluates 64 AaBb-Re inputs with five configurations. The
expected solved counts are:

| Configuration | Solved / 64 |
|---|---:|
| Z3-Noodler-Mod | 64 |
| Z3-Noodler-Mod with border overlap acceleration disabled | 32 |
| Z3-Noodler | 12 |
| cvc5 | 20 |
| OSTRICH | 12 |

To run the full evaluation, omit `--smoke-test`:

```sh
sudo env DBUS_SESSION_BUS_ADDRESS=unix:path=/run/dbus/system_bus_socket \
  ./run.sh --threads 2
```

All results are written to a timestamped directory under
`experiment/evaluation-results/`, including `final-results.md` and detailed
HTML, CSV, and XML results. Runs in the same extracted directory reuse existing
results from the evaluation cache.

## Build from source

The commands below build Z3-Noodler-C, corresponding to
`z3-noodler-mod` in the artifact. Use Ubuntu 25.04, preferably the TACAS 2026 VM,
to match the artifact's build environment.

```sh
sudo apt-get install -y build-essential cmake ninja-build python3 git

git clone https://gitlab.com/Wu-02/z3-noodler.git
cd z3-noodler
git checkout 8cc3

git clone https://github.com/VeriFIT/mata.git build/_deps/mata-src
git -C build/_deps/mata-src checkout 136a

cmake -S . -B cmake-build-artifact -G Ninja \
  -DCMAKE_BUILD_TYPE=Release \
  -DZ3_BUILD_EXECUTABLE=ON \
  -DZ3_BUILD_LIBZ3_SHARED=OFF \
  -DCMAKE_DISABLE_FIND_PACKAGE_mata=TRUE \
  -DFETCHCONTENT_SOURCE_DIR_MATA="$PWD/build/_deps/mata-src"
cmake --build cmake-build-artifact --target z3 --parallel 4
```

The resulting executable
is `cmake-build-artifact/z3`.

Run it on an SMT-LIB input:

```sh
./cmake-build-artifact/z3 example.smt2
```

To disable border overlap acceleration, as in the ablation experiment:

```sh
./cmake-build-artifact/z3 smt.str.border_overlap_acceleration=false example.smt2
```

## Licenses and upstream documentation

See [LICENSE.md](LICENSE.md) and [LICENSE_Z3.txt](LICENSE_Z3.txt) for license
information. Upstream documentation is available in
[README-Z3.md](README-Z3.md), [README-CMake.md](README-CMake.md), and
[ADDITIONAL_FUNCTIONS.md](ADDITIONAL_FUNCTIONS.md).
