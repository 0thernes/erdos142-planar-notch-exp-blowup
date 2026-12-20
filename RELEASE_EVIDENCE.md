# Midpoint inequalities on a planar notch and binary grids

## How to cite this software

The latest archival tag reviewed here is [v1.0.2](https://github.com/0thernes/erdos142-planar-notch-exp-blowup/releases/tag/v1.0.2) from 2026-12-16 UTC. Its Git commit is [bb31c496681cf92ee6a8322471de0acbff7036be](https://github.com/0thernes/erdos142-planar-notch-exp-blowup/tree/bb31c496681cf92ee6a8322471de0acbff7036be). The citation refers to that edition. For subsequent changes record the actual commit as well. The working tree contains unreleased corrections. No published tag or DOI was replaced.

The [previous main revision](https://github.com/0thernes/erdos142-planar-notch-exp-blowup/tree/f757f11001df5ec064b7ca0b0e386988915b52a1) carried version 1.0.0 in VERSION, 1.0.0 in the citation, 1.0.0 in the Lake package and 1.0.2 in the Zenodo template. The version fields here follow the GitHub release label. This convention does not change older ZIP contents. A future release requires a new version, date and matching source reference.

The former template linked [a Software Heritage snapshot](https://archive.softwareheritage.org/swh:1:snp:f69fe97f48f927630d65b7419db6f56216cdb834). A snapshot records repository references at a point in time. Check its branch or tag target against the desired revision before citing it. It cannot serve as a permanent identity for every future release. The timestamp response and older verification receipt apply only to their original inputs. No current timestamp or new independent kernel attestation is claimed.

## Mathematical scope

The uniform separation condition and the distinct-endpoint condition must be distinguished. Finite-grid inequalities require the stated scales and domain. This AI-assisted research software accompanies an unrefereed study. The original paper and supplementary material are retained as historical documents. Earlier priority descriptions and declaration names carry no additional proof content. The software supplies no resolution of Erdős problem 142.

The [core report list](NotchBlowup/VerifyAxioms.lean) names 25 declarations. The [comparator](lean/Solution.lean) supplies the following 2 targets.

- `Challenge.planar_notch_uniform_and_full_obstruction`
- `Challenge.binary_grid_and_strict_endpoint_dichotomy`

The live check rejects missing, extra, repeated or reordered reports, unexpected output and dependencies outside propext, Classical.choice and Quot.sound. Statement templates can contain deliberate proof placeholders. They are excluded from the solution checks. These checks test declared dependencies. They do not establish external comparator acceptance, novelty, or the validity of hypotheses beyond the formal statements.

## Rebuild

Use Git, Python 3.11 or later and the [Lean toolchain](lean-toolchain). Start in a clean LF checkout. The checksum check compares the entire Git inventory against CHECKSUMS.sha256 and excludes only the manifest itself. A checksum establishes byte agreement only if the reference is trusted.

~~~sh
git rev-parse HEAD
python3 -B -O scripts/check_evidence.py
lake build
lake env lean -DwarningAsError=true NotchBlowup/VerifyAxioms.lean
lake env lean -DwarningAsError=true lean/Solution.lean
python3 -B -O scripts/check_evidence.py --lean
lake env leanchecker --fresh NotchBlowup
~~~

See the [workflow](.github/workflows/verify.yml) for additional project-specific commands. The local checker also accepts a proposed tag via --tag. Before tagging a new version, review the citation revision and date independently.
