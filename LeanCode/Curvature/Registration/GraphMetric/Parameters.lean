import Curvature.Registration.GraphMetric.Boost
import Curvature.Registration.MatchedData
import Curvature.Registration.BoostDerivatives.Clocks

/-!
# Differentiating a graph at an included time

For st:fd034-2:graph-metric the parameter set need only have a unique
differential at the point. In particular it can be relatively open in
the closed physical time interval, at either end.
-/

open Filter Module Set Metric Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Temporal (Leaf inclusion Model)
open Scalar (Target)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)
local notation "A" => 𝓘(ℝ,Model)

namespace GraphMetric

variable {E H M E' H' M' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] [TopologicalSpace M'] [ChartedSpace H' M']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    {P : Model → M} {Φ : M → M'} {D : Set Model} {η : Model → ℝ}
    {t : M → ℝ} {Y : M' → Target} {z : Model}

theorem unique {a b : ℝ} (hab : a < b) (hz : z.1 ∈ Icc a b)
    (hd : D ∈ 𝓝[Icc a b ×ˢ (univ : Set X)] z)
    (hs : D ⊆ Icc a b ×ˢ (univ : Set X)) :
    UniqueDiffWithinAt ℝ D z := by
  have H := ((uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ) z ⟨hz,mem_univ _⟩
  have h := H.inter' hd
  rwa [inter_eq_right.mpr hs] at h

theorem clock_deriv (hD : UniqueDiffWithinAt ℝ D z)
    (hP : MDifferentiableWithinAt A I P D z) (ht : MDifferentiableAt I 𝓘(ℝ,ℝ) t (P z))
    (he : EqOn (t ∘ P) Prod.fst D) (hz : z ∈ D) (v : Model) :
    mvfderiv I t (P z) (mfderivWithin A I P D z v) = v.1 := by
  have H := mfderiv_comp_mfderivWithin z ht hP hD.uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin, fderivWithin_congr he (he hz),
    hasFDerivAt_fst.hasFDerivWithinAt.fderivWithin hD] at H
  exact (DFunLike.congr_fun H v).symm

theorem vector_deriv (hD : UniqueDiffWithinAt ℝ D z)
    (hP : MDifferentiableWithinAt A I P D z) (hη : DifferentiableWithinAt ℝ η D z)
    (hΦ : MDifferentiableAt I I' Φ (P z)) (hY : MDifferentiableAt I' D₄ Y (Φ (P z)))
    (he : EqOn (Y ∘ Φ ∘ P) (fun w => Einstein.point (η w) w.2) D) (hz : z ∈ D) (v : Model) :
    mvfderiv I' Y (Φ (P z)) (mfderiv I I' Φ (P z) (mfderivWithin A I P D z v)) =
      Einstein.point (fderivWithin ℝ η D z v) v.2 := by
  have H := mfderiv_comp_mfderivWithin z (hY.comp (P z) hΦ) hP hD.uniqueMDiffWithinAt
  have hd := Einstein.spacetime.hasFDerivAt.comp_hasFDerivWithinAt z
    (hη.hasFDerivWithinAt.prodMk hasFDerivAt_snd.hasFDerivWithinAt)
  have he' : EqOn ((Y ∘ Φ) ∘ P) (Einstein.spacetime ∘ fun w : Model => (η w,w.2)) D := he
  rw [mfderivWithin_eq_fderivWithin, fderivWithin_congr he' (he' hz),hd.fderivWithin hD,
    mfderiv_comp _ hY hΦ] at H
  exact (DFunLike.congr_fun H v).symm

end GraphMetric

namespace MatchedData
variable {E H M N E' H' M' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] [TopologicalSpace M'] [ChartedSpace H' M']
    [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M'] [SecondCountableTopology M'] [MeasurableSpace M'] [BorelSpace M']
    [T2Space N] [SecondCountableTopology N] [ConnectedSpace N] [IsManifold S ∞ N]
    {p : CapParameters} {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ} {F : ℝ × N → M}
    {γ : BilinearField S N} {I' : ModelWithCorners ℝ E' H'} [IsManifold I' ∞ M']
    {g' : BilinearField I' M'} {J' : Time.Domain} {τ : M' → ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    [∀ s : J', ChartedSpace X (Leaf J' τ s)] [∀ s : J', IsManifold S ∞ (Leaf J' τ s)]
    (d : MatchedData p I g J t F γ I' g' J' τ)

variable {q : M} {W : Set M} {Φ : M → M'}

theorem reference_boost (hΦ : IsometryOn I I' g g' W Φ) (hq : q ∈ W)
    (hl : Φ q ∈ d.reference.y.source) (hi : d.reference.y.toFun (Φ q) ∈ p.Q)
    (hf : ∀ v, d.physical.orientation.future q v →
      d.reference.orientation.future (Φ q) (mfderiv I I' Φ q v))
    (hν : Boost.value I I' g g' t τ Φ q ≤ 5/4) :
    d.reference.Boost (Φ q) (mfderiv I I' Φ q (normal I g t q)) (Boost.value I I' g g' t τ Φ q) := by
  have h₀ := Boost.one_le d.reference.metric d.physical.orientation d.reference.orientation
    d.physical.space.slab.timelike d.reference.timelike
    d.physical.space.slab.negative_gradient_future d.reference.past hΦ hq hf
  refine ⟨hl,hi,(hΦ.metric _ hq _ _).symm.trans (normal_unit (d.physical.space.slab.timelike _)),
    ?_,zero_lt_one.trans_le h₀,hν⟩
  rw [Boost.value,neg_neg]

end MatchedData
end Curvature.Registration
