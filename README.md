# The L² curvature conjecture

This repository contains a complete formal proof, in [Lean 4](https://lean-lang.org), of the bounded $L^2$ curvature conjecture for the Einstein vacuum equations. The proof has about 1.5 million lines of Lean code, or 1.1 million without comments and blank lines. The conjecture is due to Sergiu Klainerman. It was originally proved by Sergiu Klainerman, Igor Rodnianski and Jérémie Szeftel, a landmark result in mathematical general relativity:

> S. Klainerman, I. Rodnianski, J. Szeftel, [The bounded $L^2$ curvature conjecture](https://doi.org/10.1007/s00222-014-0567-3), *Inventiones mathematicae* 202 (2015), 91–216. [arXiv:1204.1767](https://arxiv.org/abs/1204.1767)

The theorem guarantees that a solution of the Einstein vacuum equations exists for a time that depends only on the $L^2$ size of its initial curvature and on a lower bound for the volume of small balls.

| File | Content |
|:---|:---|
| [Showcase.lean](Showcase.lean) | **What is proved.** The exact statement in Lean with all definitions. The file only uses [mathlib](https://github.com/leanprover-community/mathlib4) and can be read on its own. |
| [Blueprint.pdf](Blueprint.pdf) | **The proof on paper.** All arguments in ordinary mathematical language, 2,003 pages. The TeX files are in [Blueprint](Blueprint). |
| [LeanCode](LeanCode) | **The proof in Lean**, with instructions for checking it. |

## The theorem

**Theorem.** For all $M\ge0$ and $\nu>0$ there are a time $T>0$ and constants $C$ and $A_m$ such that the following holds. Let $(S,g,k)$ be smooth, complete, maximal vacuum initial data with one asymptotically flat end. Assume that

$$\lVert\mathrm{Ric}\rVert_{L^2}+\lVert\nabla k\rVert_{L^2}\le M,$$

that the volume radius, the infimum of $\mathrm{vol}(B(x,r))/r^3$ over $x\in S$ and $0<r\le1$, is at least $\nu$, and that all derivatives of $\mathrm{Ric}$ and $\nabla k$ are in $L^2$. Then there is a unique smooth solution

$$\mathbf g=-n^2dt^2+g_t\qquad\text{on }[0,T]\times S$$

of the Einstein vacuum equations with these initial data whose slices are complete maximal Cauchy hypersurfaces, asymptotically flat continuously in time, and whose lapse $n$ tends to one at infinity. On every slice, the spacetime curvature $\mathbf R$ and the second fundamental form $k$ satisfy

$$\lVert\mathbf R\rVert_{L^2}+\lVert\nabla k\rVert_{L^2}\le C,$$

the volume radius is at least $1/C$, and for every $m\ge1$

$$\sum_{j\le m}\lVert\mathbf D^j\mathbf R\rVert_{L^2}\le A_m\sum_{j\le m}\left(\lVert\nabla^j\mathrm{Ric}\rVert_{L^2}+\lVert\nabla^{j+1}k\rVert_{L^2}\right),$$

where $\mathbf D$ is the covariant derivative of the spacetime and the right side is taken on the initial slice.

This is the Lean formulation from [Showcase.lean](Showcase.lean):

```lean
theorem bounded_L2_curvature (M ν : ℝ≥0) (hν : 0 < ν) :
    ∃ (T : ℝ) (C : ℝ≥0) (A : ℕ → ℝ≥0), 0 < T ∧ 0 < C ∧ ∀ D : InitialData,
      D.AsymptoticallyFlat → (∀ m, D.size m < ⊤) → D.size 0 ≤ M → ν ≤ volumeRadius D.g →
      ∃ E : Development D T,
        (∀ t ∈ Icc 0 T, E.curvature 0 t + E.secondForm 1 t ≤ C ∧ 1 / C ≤ volumeRadius (E.g t)) ∧
        (∀ m ≥ 1, ∀ t ∈ Icc 0 T,
          ∑ j ∈ Finset.range (m + 1), E.curvature j t ≤ A m * D.size m) ∧
        FlatFamily (Icc 0 T) (fun t => (E.g t).inner) E.k ∧
        ∀ T' : ℝ, ∀ E' : Development D T', ∀ t ∈ Icc 0 (min T T'),
          E'.n t = E.n t ∧ E'.g t = E.g t
```

## What has been verified

* Lean has checked the whole proof. It depends only on the three standard axioms `propext`, `Classical.choice` and `Quot.sound`.
* [Showcase.lean](Showcase.lean) only states the theorems, with the placeholder `sorry` instead of the proofs. [Showcase_WithProofs.lean](LeanCode/Showcase_WithProofs.lean) is the same file with the proofs.
* All data and solutions are smooth. The theorems do not claim existence for rough data.
* All 2,533 numbered statements of the blueprint, including definitions and remarks, are formalized. [This table](LeanCode/ledger.tsv) lists the Lean names for each of them.

## The blueprint

The blueprint is the proof that was formalized. It spells out every step down to results that are in mathlib, and it follows the strategy of the original proof and Szeftel's construction of the parametrix. The theorem above is [Theorem 1.19](Blueprint.pdf#page=21) on page 21, and the estimates for a given solution are [Theorem 1.20](Blueprint.pdf#page=25) on page 25. [Section 2](Blueprint.pdf#page=37) on page 37 explains how the proof is organized.

| Part | Subject | Sections | Pages |
|---:|:---|---:|---:|
| 1 | [The main theorems and Fourier analysis](Blueprint/part01.tex) | 1–5 | [6–92](Blueprint.pdf#page=6) |
| 2 | [Energy spaces, operators and geometric identities](Blueprint/part02.tex) | 6–10 | [93–207](Blueprint.pdf#page=93) |
| 3 | [Elliptic regularity and the harmonic radius](Blueprint/part03.tex) | 11–17 | [208–319](Blueprint.pdf#page=208) |
| 4 | [Wave energy and the parabolic graph equation](Blueprint/part04.tex) | 18–21 | [320–403](Blueprint.pdf#page=320) |
| 5 | [Heat flow, trace estimates and local existence](Blueprint/part05.tex) | 22–27 | [404–523](Blueprint.pdf#page=404) |
| 6 | [Maximal graphs, null measures and registration](Blueprint/part06.tex) | 28–32 | [524–635](Blueprint.pdf#page=524) |
| 7 | [Small data and the Coulomb frame](Blueprint/part07.tex) | 33–40 | [636–755](Blueprint.pdf#page=636) |
| 8 | [Constraint extension and the initial optical function](Blueprint/part08.tex) | 41–55 | [756–875](Blueprint.pdf#page=756) |
| 9 | [Fourier integral operators and the initial inverse](Blueprint/part09.tex) | 56–68 | [876–944](Blueprint.pdf#page=876) |
| 10 | [Exterior geometry, transported frames and cap traces](Blueprint/part10.tex) | 69–74 | [945–1037](Blueprint.pdf#page=945) |
| 11 | [Optical estimates and curvature potentials](Blueprint/part11.tex) | 75–79 | [1038–1140](Blueprint.pdf#page=1038) |
| 12 | [Angular alignment and the optical bootstrap](Blueprint/part12.tex) | 80–84 | [1141–1231](Blueprint.pdf#page=1141) |
| 13 | [Signed angular sums and shear](Blueprint/part13.tex) | 85–93 | [1232–1306](Blueprint.pdf#page=1232) |
| 14 | [Quadratic contractions and the scalar error](Blueprint/part14.tex) | 94–98 | [1307–1398](Blueprint.pdf#page=1307) |
| 15 | [Strichartz estimates for the parametrix](Blueprint/part15.tex) | 99–103 | [1399–1484](Blueprint.pdf#page=1399) |
| 16 | [Wave representation and bilinear estimates](Blueprint/part16.tex) | 104–111 | [1485–1593](Blueprint.pdf#page=1485) |
| 17 | [Elliptic recovery and higher derivatives](Blueprint/part17.tex) | 112–118 | [1594–1688](Blueprint.pdf#page=1594) |
| 18 | [The bootstrap argument and transfer of the bounds](Blueprint/part18.tex) | 119–125 | [1689–1808](Blueprint.pdf#page=1689) |
| 19 | [Higher-order energy and local continuation](Blueprint/part19.tex) | 126–132 | [1809–1906](Blueprint.pdf#page=1809) |
| 20 | [Continuation, proof of the main theorem and uniqueness](Blueprint/part20.tex) | 133–138 | [1907–2001](Blueprint.pdf#page=1907) |

## Compile the proof yourself

You need Git, [elan](https://github.com/leanprover/elan) and about 40 GB of free disk space. Elan installs the right version of Lean automatically. Then run

```sh
git clone https://github.com/lukasliehr/L2-Curvature-Conjecture.git
cd L2-Curvature-Conjecture/LeanCode
lake exe cache get
lake build Showcase
lake env lean scripts/Compare.lean
```

* `lake exe cache get` downloads the compiled mathlib.
* `lake build Showcase` compiles the whole proof, about 12,000 files. This takes roughly ten hours of computing time, divided among the cores of your processor. At the end you should see `Build completed successfully`. The two warnings about `sorry` belong to `Showcase.lean`, which only states the theorems.
* The last command confirms that `Showcase_WithProofs.lean` proves exactly the statements of `Showcase.lean` and prints the axioms that the proofs use.

The [Lean folder](LeanCode/README.md#check-the-proof) describes a longer check, in which the kernel of Lean verifies every file a second time.
