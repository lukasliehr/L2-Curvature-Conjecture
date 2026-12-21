import Curvature.Alignment.MatrixRoots

/-!
# Matrices and scalar functions of the graph coefficients

Items (5), (10) and (13) of `st:initial-angular:forced-strip:background`.
Use the Frobenius topology on the symmetric subspace and the
real spectral decomposition for an arbitrary finite coordinate set.
-/

open Filter Matrix Set
open scoped Matrix.Norms.Frobenius ContDiff Real Topology
noncomputable section

namespace Curvature.Initial.ForcedStrip.Background
open Einstein (Sym)
open Alignment.MatrixRoots (inverse cone)

theorem cone_calculus (n : ℕ) :
    IsOpen (cone n) ∧ ContDiffOn ℝ ∞ inverse (cone n) ∧
      ContDiff ℝ ∞ (fun G : Sym n => G.val.det) :=
  ⟨Alignment.MatrixRoots.isOpen_cone _,Alignment.MatrixRoots.inverse_smooth _,
    Alignment.MatrixRoots.det_smooth _⟩

theorem scalar_sqrt {a : ℝ} (ha : a ≠ 0) (k : ℕ∞ω) : ContDiffAt ℝ k Real.sqrt a :=
  Real.contDiffAt_sqrt ha

theorem reciprocal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} {k : ℕ∞ω} (hf : ContDiffAt ℝ k f x) (h : f x ≠ 0) :
    ContDiffAt ℝ k (fun y => (f y)⁻¹) x := hf.inv h

theorem inverse_sqrt (k : ℕ∞ω) :
    ContDiffOn ℝ k Real.sqrt (Ioi 0) ∧
    ContDiffOn ℝ k (fun a : ℝ => (√a)⁻¹) (Ioi 0) ∧
    ContDiffOn ℝ k (fun a : ℝ => a ^ (-(1/2:ℝ))) (Ioi 0) := by
  have hs : ContDiffOn ℝ k Real.sqrt (Ioi 0) :=
    fun _ ha => (scalar_sqrt (ne_of_gt ha) k).contDiffWithinAt
  have hi := hs.inv fun _ ha => (Real.sqrt_pos.mpr ha).ne'
  exact ⟨hs,hi,hi.congr fun a ha => by
    rw [Real.rpow_neg (le_of_lt ha),← Real.sqrt_eq_rpow,Pi.inv_apply]⟩

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem determinant_polynomial (G : Matrix J J ℝ) :
    G.det = ∑ σ : Equiv.Perm J, Equiv.Perm.sign σ • ∏ i, G (σ i) i :=
  G.det_apply

theorem spectral {G : Matrix J J ℝ} (h : G.IsSymm) :
    ∃ (e : OrthonormalBasis J ℝ (EuclideanSpace ℝ J)) (v : J → ℝ)
      (U : Matrix.unitaryGroup J ℝ), (∀ i, G *ᵥ (e i).ofLp = v i • (e i).ofLp) ∧
        (∀ i j, U i j = e j i) ∧
        G = (U : Matrix J J ℝ) * diagonal v * (U : Matrix J J ℝ)ᵀ ∧
        G.det = ∏ i, v i := by
  have hg := Matrix.isHermitian_iff_isSymm.mpr h
  refine ⟨hg.eigenvectorBasis,hg.eigenvalues,hg.eigenvectorUnitary,hg.mulVec_eigenvectorBasis,
    fun i j => rfl,?_,hg.det_eq_prod_eigenvalues⟩
  simpa only [Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using! hg.spectral_theorem

theorem adjugate (G : Matrix J J ℝ) :
    G * G.adjugate = G.det • (1 : Matrix J J ℝ) ∧ G⁻¹ = G.det⁻¹ • G.adjugate :=
  ⟨Matrix.mul_adjugate _,by rw [Matrix.inv_def,Ring.inverse_eq_inv]⟩

end Curvature.Initial.ForcedStrip.Background
