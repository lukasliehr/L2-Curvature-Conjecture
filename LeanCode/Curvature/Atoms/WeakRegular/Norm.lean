import Curvature.Atoms.FaceMeasure
import Curvature.Atoms.WeakRegular.Face

/-!
# Leaf membership and the sliced extended norm

Definition 36.3 (`st:strategyoftheproof:weakly-regular`). The normal
of the section lifts through the prescribed clock fibre. All
finite-exponent norms use the same normalized face measure and hence
the lapse weight in the sliced formula.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology

noncomputable section

namespace Curvature.Atoms.NullFace

open Bel.Boundary Observer

local notation "A" => 𝓡∂ 3
local notation "S" => 𝓘(ℝ,Plane)
local notation "R" => 𝓘(ℝ,ℝ)

variable {F K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) M] [ChartedSpace K N]
    {J : ModelWithCorners ℝ F K} {g : BilinearField J N} {t : N → ℝ} {a b : ℝ}
    {j : M → N} (h : NullFace J g t a b j)
    [IsManifold (𝓡∂ 3) ∞ M] [IsManifold J ∞ N]

section Leaf

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {I : Time.Domain} {Y : I → Type*} [∀ r, TopologicalSpace (Y r)]
    [∀ r, ChartedSpace V (Y r)] [∀ r, IsManifold 𝓘(ℝ,V) ∞ (Y r)] {i : ∀ r, Y r → N}
    (H : Coarea.TemporalSlab (V := V) J g I t Y i)

include H

omit [IsManifold (𝓡∂ 3) ∞ M] in
private theorem lift_normal {q : N} (w : TangentSpace J q)
    (ht : mvfderiv J t q w = 0) (hu : g q w w = 1) (r : I) (x : Y r) (he : i r x = q) :
    ∃ v : TangentSpace 𝓘(ℝ,V) x, HEq (mfderiv 𝓘(ℝ,V) J (i r) x v) w ∧
      inducedField 𝓘(ℝ,V) J (i r) g x v v = 1 := by
  subst q
  have hw : w ∈ LinearMap.range (mfderiv 𝓘(ℝ,V) J (i r) x).toLinearMap := by
    rw [H.tangent_eq_ker]
    exact ht
  obtain ⟨v,hv⟩ := hw
  change mfderiv 𝓘(ℝ,V) J (i r) x v = w at hv
  exact ⟨v,heq_of_eq hv,by rw [inducedField_apply,hv,hu]⟩

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem normal_mem_leaf (p : M) (r : I) (x : Y r) (he : i r x = j p) :
    ∃ v : TangentSpace 𝓘(ℝ,V) x, HEq (mfderiv 𝓘(ℝ,V) J (i r) x v) (h.Nfield p) ∧
      inducedField 𝓘(ℝ,V) J (i r) g x v v = 1 :=
  lift_normal H (h.Nfield p) (h.normal_field p).2.2 (h.normal_field p).2.1 r x he

end Leaf

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- Apply the field norm version to a scalar length for a varying
bundle, with empty sections contributing zero. -/
theorem norm_sliced {Z : Type*} [NormedAddCommGroup Z] {f : M → Z}
    (hf : Measurable (fun p => ‖f p‖ₑ)) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm f (ENNReal.ofReal q) h.faceMeasure ^ q =
      ∫⁻ s in Icc a b, ∫⁻ p, ‖f p.val‖ₑ ^ q * ENNReal.ofReal (lapse J g t (j p.val))
        ∂h.area s := by
  have hp := zero_lt_one.trans_le hq
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hp.le,one_div,ENNReal.rpow_inv_rpow hp.ne']
  exact (h.face_measure (G := fun p => ‖f p‖ₑ ^ q) (hf.pow_const q)).2.1

end Curvature.Atoms.NullFace
