import Curvature.Weighted.Elliptic.Conjugation.Slots
import Curvature.Weighted.Multiplier

/-!
# Shifted weighted Leibniz expansion

In `st:weighted-elliptic-b:conjugation`, differentiating a global
multiplier only requires bounds on the coordinate image of the
cutoff support. All terms below are restricted to that image.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
open Mixed (derivs subindices mem_subindices binomial)
open Sobolev (axis)

namespace CoreAtlas
variable (A : CoreAtlas M) {s : ℕ} {p δ γ : ℝ} (P : Profile p)
    {α β : Weighted.Index} {u : M → ℝ}

def zone (q : A.Index) : Set X := A.chart q '' tsupport (A.ζ q)

theorem slot_support (hu : LocalScalar s u) (q : A.Index) (δ : ℝ) (ha : degree α ≤ s) :
    eLpNorm (A.slot q δ α u) 2 volume =
      eLpNorm (A.slot q δ α u) 2 (volume.restrict (A.zone q)) := by
  let V : Region := ⟨(A.zone q)ᶜ,(A.closed_image q).isOpen_compl⟩
  have hz : A.scalarPiece u q =ᵐ[vol V] 0 :=
    (ae_restrict_mem V.isOpen.measurableSet).mono fun _ hx => A.piece_off q _ hx
  have hd := (A.scalarPiece_local hu q).vanish le_top hz ha
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict (show MeasurableSet (A.zone q) from (A.closed_image q).measurableSet)]
  apply eLpNorm_congr_ae
  filter_upwards [(ae_restrict_iff' V.isOpen.measurableSet).mp hd] with x hx
  by_cases hm : x ∈ A.zone q
  · exact (indicator_of_mem hm _).symm
  rw [indicator_of_notMem hm,slot,hx hm]
  exact mul_zero _

def partTerm (q : A.Index) (δ : ℝ) (α β : Weighted.Index) (u : M → ℝ) (x : X) :=
  (binomial α β : ℝ) * (A.localCoeff P q (α-β) x * A.slot q δ β u x)

theorem partTerm_measurable (hu : LocalScalar s u) (q : A.Index) (δ : ℝ)
    (ha : degree α ≤ s) (β : Weighted.Index) (hb : β ∈ subindices α) :
    AEStronglyMeasurable (A.partTerm P q δ α β u) (volume.restrict (A.zone q)) := by
  have hc := A.coordinateWeight_continuous q
  have h : ContinuousOn (A.localCoeff P q (α-β)) (A.chart q).target :=
    (((hc.pow _).div (hc.rpow_const (fun x => Or.inl (A.coordinateWeight_pos q x).ne'))
      (fun x => (Real.rpow_pos_of_pos (A.coordinateWeight_pos q x) p).ne')).continuousOn).mul
      (Mixed.smooth_derivs axis (A.chart_factor_smooth P q) (A.chart q).open_target _).continuousOn
  exact (((h.mono (A.image_target q)).aestronglyMeasurable (A.closed_image q).measurableSet).mul
    (A.slot_measurable hu q δ ((degree_mono (mem_subindices.mp hb)).trans ha)).restrict).const_smul (binomial α β : ℝ)

theorem slot_formula (hu : LocalScalar s u) (q : A.Index) (ha : degree α ≤ s)
    (hγ : γ = δ + p) :
    A.slot q γ α (A.factorFn P * u) =ᵐ[volume.restrict (A.zone q)]
      ∑ β ∈ subindices α, A.partTerm P q δ α β u := by
  let c := A.chart q
  let Ω := target c
  let m := A.factorFn P ∘ c.symm
  let z := A.scalarPiece u q
  let y := A.scalarPiece (A.factorFn P * u) q
  have hz := A.scalarPiece_local hu q
  have hy := A.scalarPiece_local (A.local_mul P hu) q
  have he : y =ᵐ[vol Ω] fun x => m x • z x := by
    filter_upwards [ae_restrict_mem c.open_target.measurableSet] with x hx
    dsimp only [y,z,m,c]
    rw [A.scalarPiece_on q _ hx,A.scalarPiece_on q _ hx,Pi.mul_apply,Function.comp_apply,
      smul_eq_mul,mul_left_comm]
  have hp := hz.restrict (le_top : Ω ≤ ⊤)
  have he' : derivative ⊤ α y =ᵐ[vol Ω] productPartial Ω m z α :=
    (hy.derivative_restrict le_top ha).symm.trans
      (((hy.restrict le_top).derivative_congr he ⟨α,mem_indices.mpr ha⟩).trans
        (hp.product_formula (A.chart_factor_smooth P q) ha))
  have hd (β : Weighted.Index) (hb : β ∈ subindices α) :=
    hz.derivative_restrict (V := Ω) le_top ((degree_mono (mem_subindices.mp hb)).trans ha)
  apply ae_restrict_of_ae_restrict_of_subset (A.image_target q)
  filter_upwards [he',ae_all_iff.mpr fun β => ae_all_iff.mpr (hd β)] with x hx hx'
  change A.load q γ α x * derivative ⊤ α y x = _
  rw [hx,productPartial,Finset.mul_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun β hb => ?_
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_eq_mul,smul_eq_mul,partTerm,localCoeff,slot,
    A.load_split hγ q (mem_subindices.mp hb),hx' β hb]
  dsimp only [m,c]
  ring

theorem term_estimate (hu : LocalScalar s u) (q : A.Index) (δ : ℝ)
    (hs : s ≤ 2) (ha : degree α ≤ s) (β : Weighted.Index) (hb : β ∈ subindices α) :
    eLpNorm (A.partTerm P q δ α β u) 2 (volume.restrict (A.zone q)) ≤
      ENNReal.ofReal (binomial α β) * (A.maxCoeff P q * A.scalarNorm s δ u) := by
  have hh := (degree_mono (mem_subindices.mp hb)).trans ha
  have hle : degree (α-β) ≤ 2 :=
    (degree_mono (show α-β ≤ α from fun i => Nat.sub_le (α i) (β i))).trans (ha.trans hs)
  change eLpNorm ((binomial α β : ℝ) • (fun x =>
    A.localCoeff P q (α-β) x * A.slot q δ β u x)) 2 _ ≤ _
  rw [eLpNorm_const_smul,Real.enorm_of_nonneg (Nat.cast_nonneg _)]
  refine mul_le_mul_right (le_trans ?_ (mul_le_mul_right (le_trans
    (eLpNorm_mono_measure _ (Measure.restrict_le_self (s := A.zone q))) (A.slot_bound q δ hh u)) _)) _
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' _ (A.slot_measurable hu q δ hh).restrict
  filter_upwards [ae_restrict_mem (A.closed_image q).measurableSet] with x hx
  rw [enorm_mul]
  exact mul_le_mul_left (A.coeff_bound P q ⟨α-β,mem_indices.mpr hle⟩ hx) _

theorem slot_estimate (hu : LocalScalar s u) (q : A.Index)
    (hs : s ≤ 2) (ha : degree α ≤ s) (hγ : γ = δ + p) :
    eLpNorm (A.slot q γ α (A.factorFn P * u)) 2 volume ≤
      4 * (A.maxCoeff P q * A.scalarNorm s δ u) := by
  rw [A.slot_support (A.local_mul P hu) q γ ha,eLpNorm_congr_ae (A.slot_formula P hu q ha hγ)]
  refine (eLpNorm_sum_le (A.partTerm_measurable P hu q δ ha) (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
    ((Finset.sum_le_sum (A.term_estimate P hu q δ hs ha)).trans ?_)
  rw [← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _),
    Wave.Multipliers.total_binomial]
  apply mul_le_mul_left
  rw [← ENNReal.ofReal_ofNat (n := 4)]
  exact ENNReal.ofReal_le_ofReal ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (ha.trans hs)).trans_eq (by norm_num))

end CoreAtlas
end Curvature.Weighted.Elliptic
