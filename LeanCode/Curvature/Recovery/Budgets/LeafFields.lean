import Curvature.Recovery.Budgets.LeafScalar
import Curvature.Recovery.Budgets.Prefix

/-!
# The scalar estimates on the leaves of a prefix datum

Lemma `st:fd179-1:leaf`. In the coordinate `x` the metric of a leaf of the framed product is the
leaf metric of the data, and its frame is the given spatial frame. The entries of the rotation array
of this frame are entries of the spatial connection `A`. By (a) of `st:fd179-1:low` its `L³` norm is
therefore at most `C_g η ≤ 1` for `η ≤ ρ = 1/C_g`. The constant depends only on `K_ℓ`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Recovery.Budgets

open Aggregation.CapInputs (hilbertMetric hilbertModel)
open DivCurl (arrayNorm)
open Harmonic (X volumeMeasure)
open LowReference (LeafEstimates ProductEstimates)
open Optical.Lapse (arrayNorm_injective)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A₂" => hilbertModel
local notation "S₃" => 𝓘(ℝ,X)

/-! ### Dependence on the metric and the frame -/

section Congruence

variable {b b' : BilinearField S₃ X}

/-- The scalar estimates depend only on the metric and on the vectors of the frame. -/
theorem leafEstimates_congr {hb : IsRiemannian S₃ b} {hb' : IsRiemannian S₃ b'}
    {F : LeafInverse.Frame b} {F' : LeafInverse.Frame b'} {K : ℝ} (h : b = b')
    (he : ∀ x i, (F.e x i : X) = F'.e x i) (H : LeafEstimates hb' F' K) :
    LeafEstimates hb F K := by
  subst h
  have hF : F = F' := by
    obtain ⟨e,_,_⟩ := F
    obtain ⟨e',_,_⟩ := F'
    obtain rfl : e = e' := funext fun x => Basis.eq_of_apply_eq (he x)
    rfl
  exact hF ▸ H

theorem leafNorm_congr (hb : IsRiemannian S₃ b) (hb' : IsRiemannian S₃ b') (h : b = b')
    (f : X → ℝ) (p : ℝ≥0∞) :
    eLpNorm f p (volumeMeasure hb) = eLpNorm f p (volumeMeasure hb') := by
  subst h
  rfl

end Congruence

/-! ### The leaves of a reference product -/

namespace ReferenceProduct

variable {S : ℝ} (D : ReferenceProduct S) (s : D.framed.J)

/-- The metric of a leaf in the coordinate `x`. -/
theorem leaf_metric : inducedField S₃ A₂ (D.framed.leaf s) (hilbertMetric D.jet.slabMetric) =
    D.jet.leafMetric s.val := (D.framed.coordinates (D.framed.leaf s 0)).2.2 s

/-- The spatial frame of a leaf in the coordinate `x`. -/
theorem leaf_frame (x : X) (i : Fin 3) :
    ((spatialFrame D.jet.euclidean (D.framed.slab.level s)).e x i : X) =
      (D.jet.leafBasis s.property).e x i := by
  have hs (y : X) : (s.val,y) ∈ Icc 0 S ×ˢ (univ : Set X) := ⟨s.property,mem_univ y⟩
  have h₁ := D.framed.chart.slice_deriv hs x (D.jet.euclidean.leafE S₃ (D.framed.leaf s) i x)
  have h₂ := D.jet.euclidean.push_leafE (D.framed.slab.level s) i x
  have h₃ := D.framed.chart.frame_eq i (D.framed.leaf s x)
  have h₄ := (h₁.symm.trans (congrArg _ h₂)).trans h₃
  have h₅ : D.framed.chart.map (D.framed.leaf s x) = (s.val,x) := D.framed.chart.map_slice hs x
  rw [h₅] at h₄
  refine (D.jet.euclidean.leafFrame_apply (D.framed.slab.level s) x i).trans ?_
  exact (congrArg Prod.snd h₄).trans (D.jet.leafBasis_apply s.property x i).symm

/-- The entries of the rotation array are entries of the spatial connection. -/
theorem rotation_le (x : X) :
    (D.jet.leafBasis s.property).rotationSize (D.jet.leaf_riemannian s.property) x ≤
      arrayNorm (spatialField D.jet.euclidean (D.framed.leaf s x)) := by
  have hφ : Function.Injective fun p : Fin 3 × Fin 3 × Fin 3 => (p.1,p.2.1.succ,p.2.2.succ) := by
    rintro ⟨i,j,k⟩ ⟨i',j',k'⟩ h
    simp only [Prod.mk.injEq,Fin.succ_inj] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    rfl
  rw [D.jet.leafBasis_rotationSize]
  refine le_of_eq_of_le (congrArg arrayNorm (funext fun p => ?_))
    (arrayNorm_injective hφ (spatialField D.jet.euclidean (D.framed.leaf s x)))
  exact ((congrArg (fun q => D.jet.euclidean.A p.1.succ q p.2.1.succ p.2.2.succ)
    (D.framed_leaf s x)).trans (congrFun (congrFun
      (D.jet.euclidean_A p.1.succ (s,x)) p.2.1.succ) p.2.2.succ)).symm

/-- The `L³` norm of the rotation array is bounded by (a) of `st:fd179-1:low`. -/
theorem rotation_three {Cg η : ℝ} (h : ProductEstimates D.framed Cg η) :
    eLpNorm ((D.jet.leafBasis s.property).rotationSize (D.jet.leaf_riemannian s.property)) 3
      (volumeMeasure (D.jet.leaf_riemannian s.property)) ≤ ENNReal.ofReal (Cg * η) := by
  have h₁ : D.framed.slab.leaves.slice 3 (spatialField D.jet.euclidean) s ≤
      ENNReal.ofReal (Cg * η) := by
    refine (D.framed.slab.leaves.slice_le_meet (ps := [2,3,6]) (by simp) s).trans
      (le_trans ?_ (h.leaf s))
    iterate 7 refine le_add_right ?_
    exact le_add_self
  refine le_trans ?_ h₁
  rw [← leafNorm_congr (D.jet.euclidean.spatial (D.framed.slab.level s)) _ (D.leaf_metric s)]
  exact eLpNorm_mono fun x => (Real.norm_of_nonneg (Real.sqrt_nonneg _)).trans_le
    ((D.rotation_le s x).trans (le_abs_self _))

/-- Field (c) of `st:fd179-1:low` on every leaf of a reference product of size `C_g η ≤ 1` with the
chart data of `st:fm179-2:slice-data`. -/
theorem leaf_estimates {Cg η R Kl γ β : ℝ} {N : ℝ → ℝ} (h : ProductEstimates D.framed Cg η)
    (hd : D.jet.SliceData R Kl N γ β) (hη : Cg * η ≤ 1) :
    LeafEstimates (D.jet.euclidean.spatial (D.framed.slab.level s))
      (spatialFrame D.jet.euclidean (D.framed.slab.level s)) (leafConstant Kl) :=
  leafEstimates_congr (D.leaf_metric s) (D.leaf_frame s)
    (leafEstimates_of_chart _ _ hd.toTolerances (hd.charts s.property)
      ((D.rotation_three s h).trans (ENNReal.ofReal_le_one.mpr hη)))

end ReferenceProduct

/-! ### The lemma -/

universe u

/-- **Lemma** `st:fd179-1:leaf`. For the fixed parameters of `st:fd179-1:prefix` there are
`ρ ∈ (0,1]` and `C_s ≥ 1`, chosen before the datum, such that field (c) of `st:fd179-1:low` holds
with `C_s` on every leaf of each datum of size `η = Mε ≤ ρ`. -/
theorem leaf_fields (κ : PrefixConstants) : ∃ ρ ∈ Ioc (0:ℝ) 1, ∃ Cs : ℝ, 1 ≤ Cs ∧
    ∀ (S : ℝ) (D : PrefixDatum.{u} κ S), κ.M * D.ε ≤ ρ → ∀ s : D.framed.J,
      LeafEstimates (D.jet.euclidean.spatial (D.framed.slab.level s))
        (spatialFrame D.jet.euclidean (D.framed.slab.level s)) Cs := by
  have hC := zero_lt_one.trans_le κ.one_le_Cg
  refine ⟨κ.Cg⁻¹,⟨inv_pos.mpr hC,inv_le_one_of_one_le₀ κ.one_le_Cg⟩,leafConstant κ.Kl,
    leafConstant_ge_one (zero_le_one.trans κ.one_le_Kl),fun S D hη s => ?_⟩
  refine D.leaf_estimates s D.product D.slices ?_
  calc κ.Cg * (κ.M * D.ε) ≤ κ.Cg * κ.Cg⁻¹ := mul_le_mul_of_nonneg_left hη hC.le
    _ = 1 := mul_inv_cancel₀ hC.ne'

end Curvature.Recovery.Budgets
