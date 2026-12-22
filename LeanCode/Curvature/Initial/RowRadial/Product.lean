import Curvature.Initial.RowRadial.Substitution

/-!
# Fubini with one polar substitution

All integrability assertions below retain the original outer
variables. Thus the original absolute pairing controls each
successive application of Fubini, without a new uniform estimate
on an oscillatory integral.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.RowRadial
open Angular (Sphere Space σ)
open DiagonalCaps (Geometry Caps Side)
open StructuredSymbol (Pair)
open Inversion (Seed)
open CompactPair (Coefficient Admissible wave frequencies)
open Coarea.Polar (radial)
open Differentiate (unit normalization)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


section Product
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {ρ : Measure Space}

def pack (K : X → Y → Space → ℂ) (z : (X × Y) × Space) := K z.1.1 z.1.2 z.2
def assoc (K : X → Y → Space → ℂ) (z : X × Y × Space) := K z.1 z.2.1 z.2.2
def flip (K : X → Y → Space → ℂ) (y : Y) (x : X) := K x y

structure Good (μ : Measure X) (ν : Measure Y) (ρ : Measure Space)
    (K : X → Y → Space → ℂ) : Prop where
  borel : Measurable (pack K)
  absolute : Integrable (pack K) ((μ.prod ν).prod ρ)

def total (μ : Measure X) (ν : Measure Y) (ρ : Measure Space)
    (K : X → Y → Space → ℂ) := ∫ z, pack K z ∂(μ.prod ν).prod ρ

variable {K : X → Y → Space → ℂ}

theorem rebracket (hm : Measurable (pack K)) : Measurable (assoc K) :=
  hm.comp (MeasurableEquiv.prodAssoc.symm.measurable)

variable [SFinite μ] [SFinite ν] [SFinite ρ]

omit [SFinite μ] in
theorem Good.assoc (h : Good μ ν ρ K) :
    Integrable (RowRadial.assoc K) (μ.prod (ν.prod ρ)) :=
  ((measurePreserving_prodAssoc μ ν ρ).integrable_comp_emb
    MeasurableEquiv.prodAssoc.measurableEmbedding).mp h.absolute

theorem total_assoc (μ : Measure X) (ν : Measure Y) (ρ : Measure Space)
    [SFinite ν] [SFinite ρ] (K : X → Y → Space → ℂ) :
    total μ ν ρ K = ∫ z, assoc K z ∂μ.prod (ν.prod ρ) :=
  (measurePreserving_prodAssoc μ ν ρ).integral_comp
    MeasurableEquiv.prodAssoc.measurableEmbedding (assoc K)

private theorem preserve :
    MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.prodComm : Y × X ≃ᵐ X × Y)
        (MeasurableEquiv.refl Space)) ((ν.prod μ).prod ρ) ((μ.prod ν).prod ρ) :=
  MeasurePreserving.prod Measure.measurePreserving_swap (MeasurePreserving.id ρ)

theorem Good.flip (h : Good μ ν ρ K) : Good ν μ ρ (RowRadial.flip K) :=
  ⟨h.borel.comp (preserve (μ := μ) (ν := ν) (ρ := ρ)).measurable,
    (preserve (μ := μ) (ν := ν) (ρ := ρ)).integrable_comp_of_integrable h.absolute⟩

theorem total_flip (μ : Measure X) (ν : Measure Y) (ρ : Measure Space)
    [SFinite μ] [SFinite ν] [SFinite ρ] (K : X → Y → Space → ℂ) :
    total ν μ ρ (flip K) = total μ ν ρ K :=
  (preserve (μ := μ) (ν := ν) (ρ := ρ)).integral_comp
    (MeasurableEquiv.measurableEmbedding _) (pack K)

theorem Good.outer (h : Good μ ν ρ K) :
    Integrable (fun x => ∫ y, ∫ z, K x y z ∂ρ ∂ν) μ ∧
      total μ ν ρ K = ∫ x, ∫ y, ∫ z, K x y z ∂ρ ∂ν ∂μ := by
  have ht := h.absolute.integral_prod_left
  refine ⟨ht.integral_prod_left,?_⟩
  rw [total,integral_prod _ h.absolute,integral_prod _ ht]
  rfl

theorem Good.outer_rev (h : Good μ ν ρ K) :
    Integrable (fun x => ∫ z, ∫ y, K x y z ∂ν ∂ρ) μ ∧
      total μ ν ρ K = ∫ x, ∫ z, ∫ y, K x y z ∂ν ∂ρ ∂μ := by
  have hh : (fun x => ∫ yz, RowRadial.assoc K (x,yz) ∂ν.prod ρ) =ᵐ[μ]
      fun x => ∫ z, ∫ y, K x y z ∂ν ∂ρ :=
    h.assoc.prod_right_ae.mono fun _ hx => integral_prod_symm _ hx
  exact ⟨h.assoc.integral_prod_left.congr hh,(total_assoc μ ν ρ K).trans
    ((integral_prod _ h.assoc).trans (integral_congr_ae hh))⟩

end Product

variable {A : Caps} (D : Side A) (f : D.inputs)
variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {ρ : Measure Space}
    [SFinite ν] [SFinite ρ]
    {K : Space → Y → Space → ℂ} {H : Sphere → Y → Space → ℂ}

theorem polar (u : Seed) (j : Bool) (a : Sphere → Y → Space → ℂ)
    (hk : Good (volume.restrict D.spectral) ν ρ K)
    (hH : Measurable (pack H))
    (he : ∀ ξ ∈ D.spectral, ∀ y x,
      K ξ y x = a (unit ξ) y x * orient j (pulse D f u x ξ))
    (ht : ∀ w y x, H w y x = a w y x * orient j (ray D f u x w)) :
    Good (σ.restrict D.cap) ν ρ H ∧
      total (volume.restrict D.spectral) ν ρ K = total (σ.restrict D.cap) ν ρ H := by
  have hm (p : Y × Space) : Measurable (fun ξ => K ξ p.1 p.2) :=
    (rebracket hk.borel).comp measurable_prodMk_right
  have hi : Integrable (assoc H) ((σ.restrict D.cap).prod (ν.prod ρ)) := by
    refine ⟨(rebracket hH).aestronglyMeasurable,hasFiniteIntegral_iff_enorm.mpr ?_⟩
    refine lt_of_le_of_lt ?_ (hasFiniteIntegral_iff_enorm.mp hk.assoc.2)
    rw [lintegral_prod_symm _ (rebracket hH).enorm.aemeasurable,
      lintegral_prod_symm _ (rebracket hk.borel).enorm.aemeasurable]
    refine lintegral_mono fun p => ?_
    simp only [assoc,ht]
    exact substitute_bound D f u p.2 j (a := fun w => a w p.1 p.2)
      (fun ξ hξ => he ξ hξ _ _) (hm p)
  refine ⟨⟨hH,((measurePreserving_prodAssoc (σ.restrict D.cap) ν ρ).integrable_comp_emb
    MeasurableEquiv.prodAssoc.measurableEmbedding).mpr hi⟩,?_⟩
  rw [total_assoc,total_assoc,integral_prod_symm _ hk.assoc,integral_prod_symm _ hi]
  refine integral_congr_ae (hk.assoc.prod_left_ae.mono fun p hp => ?_)
  simp only [assoc,ht]
  exact substitute D f u p.2 j (a := fun w => a w p.1 p.2)
    (fun ξ hξ => he ξ hξ _ _) (hm p) hp

end Curvature.Initial.RowRadial
