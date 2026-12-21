import Curvature.Weighted.Elliptic.Low.Height
import Curvature.Weighted.Elliptic.Geometry
import Curvature.Calculus.LapseEnergy.Order
import Curvature.Green.MaximumPrinciple

/-!
# Comparison on the negative set

Lemma `st:fm016-3:level-comparison`. The finitely many uniform
limits supply one compact level cap. Its complement contains
a point of an end at every sufficiently large radius.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

open Harmonic (laplacian volumeMeasure)
local notation "I" => 𝓘(ℝ,X)
local notation "L" => 𝓘(ℝ,ℝ)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}


namespace CoreAtlas

variable (A : CoreAtlas M)

theorem vanishes_iff (q : M → ℝ) :
    A.Vanishes q ↔ ∀ i, ∀ ε : ℝ, 0 < ε → ∃ R : ℝ,
      ∀ p ∈ Green.endTail (A.ends i) R, ‖q p‖ < ε := by
  constructor
  · intro h i ε hε
    obtain ⟨R,_,hh⟩ := h ε hε
    exact ⟨R,hh i⟩
  intro h ε hε
  choose R hR using fun i => h i ε hε
  letI : Nonempty (Fin A.ne) := ⟨⟨0,A.count⟩⟩
  let t := Finset.univ.sup' Finset.univ_nonempty R
  refine ⟨max (4*A.R₀) t,(by linarith [A.radius] : 2*A.R₀ ≤ 4*A.R₀).trans (le_max_left _ _),
    fun i p hp => hR i p ⟨hp.1,?_⟩⟩
  have he : R i ≤ t := Finset.le_sup' R (Finset.mem_univ i)
  exact (he.trans (le_max_right _ _)).trans_lt hp.2

theorem cap_proper {R : ℝ} (hR : 2*A.R₀ ≤ R) : Green.endCore A.ends R ≠ univ := by
  let i : Fin A.ne := ⟨0,A.count⟩
  obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0:X))).mpr
    (by linarith [A.radius] : 0 ≤ R+1)
  have he := mem_sphere_zero_iff_norm.mp hx
  have ht := (A.end_mem i).mpr (show A.R₀ < ‖x‖ by linarith [A.radius])
  intro h
  have hu : (A.ends i).symm x ∈ Green.endCore A.ends R := h.symm ▸ mem_univ _
  apply hu
  refine mem_iUnion.mpr ⟨i,(A.ends i).map_target ht,?_⟩
  change R < ‖A.ends i ((A.ends i).symm x)‖
  rw [(A.ends i).right_inv ht]
  linarith

theorem negative_levels {q : M → ℝ} (h : A.Vanishes q) (δ : ℝ) (hd : 0 < δ) :
    ∃ K : Set M, IsCompact K ∧ K ≠ univ ∧ ∀ x ∉ K, -q x ≤ δ := by
  obtain ⟨R,hR,he⟩ := h δ hd
  refine ⟨_,A.cap_compact R,A.cap_proper hR,fun x hx => ?_⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (not_not.mp hx)
  exact (neg_le_abs _).trans ((Real.norm_eq_abs _).symm.trans_le (he i x hi).le)

end CoreAtlas

namespace AtlasData

theorem level_comparison (A : AtlasData hg) {U q : M → ℝ}
    (_hU : ContMDiff I L ∞ U) (hq : ContMDiff I L ∞ q) (hpos : ∀ p, 0 ≤ U p)
    (ht : A.Vanishes q) (he : ∀ p, 0 ≤ -laplacian hg q p + U p * q p) :
    ∀ x, 0 ≤ q x := by
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  have hΔ (p : M) (hp : 0 < (-q) p) : 0 ≤ laplacian hg (-q) p := by
    rw [Green.LapseEnergy.negative_laplacian hg hq]
    exact (he p).trans (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos (hpos p) (neg_pos.mp hp).le))
  exact fun x => neg_nonpos.mp
    (Green.maximum_principle_of_laplacian hg hq.neg hΔ (A.negative_levels ht) x)

end AtlasData
end Curvature.Weighted.Elliptic
