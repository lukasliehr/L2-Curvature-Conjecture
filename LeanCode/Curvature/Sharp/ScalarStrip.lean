import Curvature.Sharp.ScalarStrip.Exhaustion

/-!
# Scalar increments and sixth norms on a product strip

Lemma `st:fm057-1:scalar-strip`. Derivatives use the three ordered
Cartesian coordinates and the Euclidean square sum in all slots.
The upper bound on the width is unnecessary. The line estimates
are independent of both bulk integrability and width.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology
noncomputable section

namespace Curvature.Sharp.ScalarStrip
open Sobolev (Domain axis)
open Sobolev.Grid (Triple)

theorem whole {h Z : Domain 3 → ℝ} (H : Data univ axis h Z) :
    eLpNorm h 6 volume ≤ eLpNorm h 2 volume + 4 * eLpNorm Z 2 volume := by
  have he (i) : Sobolev.Grid.space (basis i) = axis i := by
    fin_cases i
    · exact Sobolev.Grid.space_axis.1
    · exact Sobolev.Grid.space_axis.2.1
    · exact Sobolev.Grid.space_axis.2.2
  have hm := H.pullback Sobolev.Grid.space he
  rw [preimage_univ] at hm
  have hb := six_full hm
  have hh := (continuousOn_univ.mp H.continuous).aestronglyMeasurable
    (μ := (volume : Measure (Domain 3)))
  have hz := (continuousOn_univ.mp H.control).aestronglyMeasurable
    (μ := (volume : Measure (Domain 3)))
  simpa only [eLpNorm_comp_measurePreserving hh Sobolev.Grid.volume_space,
    eLpNorm_comp_measurePreserving hz Sobolev.Grid.volume_space] using hb

abbrev Plane := Domain 2
abbrev Product := ℝ × Plane

def coordinates : Triple ≃L[ℝ] Product :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr Sobolev.Grid.plane

def direction : Fin 3 → Product := ![(1,0),(0,axis 0),(0,axis 1)]

theorem direction_eq (i : Fin 3) : coordinates (basis i) = direction i := by
  have h₀ (x y : ℝ) : Sobolev.Grid.plane (x,y) 0 = x :=
    prependTime_first x ((OrthonormalBasis.singleton (Fin 1) ℝ).repr y)
  have h₁ (x y : ℝ) : Sobolev.Grid.plane (x,y) 1 = y :=
    (concat_natAdd ((OrthonormalBasis.singleton (Fin 1) ℝ).repr x)
      ((OrthonormalBasis.singleton (Fin 1) ℝ).repr y) (0:Fin 1)).trans
        (OrthonormalBasis.singleton_repr _ _)
  fin_cases i
  · change ((1:ℝ),Sobolev.Grid.plane 0) = (1,(0:Plane))
    rw [map_zero]
  · change ((0:ℝ),Sobolev.Grid.plane (1,0)) = (0,axis (0:Fin 2))
    congr 1
    ext j
    fin_cases j <;> norm_num [h₀,h₁,axis]
  · change ((0:ℝ),Sobolev.Grid.plane (0,1)) = (0,axis (1:Fin 2))
    congr 1
    ext j
    fin_cases j <;> norm_num [h₀,h₁,axis]

def strip (a b : ℝ) : Set Product := Icc a b ×ˢ univ
def measure (a b : ℝ) : Measure Product := (volume.restrict (Icc a b)).prod volume

variable {a b s t : ℝ} {h Z : Product → ℝ}

theorem strip_six (hab : 1 ≤ b-a) (H : Data (strip a b) direction h Z) :
    eLpNorm h 6 (measure a b) ≤ eLpNorm h 2 (measure a b) + 4 * eLpNorm Z 2 (measure a b) := by
  have hm := H.pullback coordinates direction_eq
  have he : coordinates ⁻¹' strip a b = Icc a b ×ˢ univ := by
    ext x; exact ⟨fun hx => ⟨hx.1,trivial⟩,fun hx => ⟨hx.1,trivial⟩⟩
  rw [he] at hm
  have hu : MeasurePreserving coordinates ((volume.restrict (Icc a b)).prod
      ((volume : Measure ℝ).prod volume)) (measure a b) :=
    (MeasurePreserving.id _).prod Sobolev.Grid.volume_plane
  have hμ : measure a b = volume.restrict (strip a b) := Measure.restrict_prod_eq_prod_univ _
  have hh : AEStronglyMeasurable h (measure a b) := by
    rw [hμ]
    exact H.continuous.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
  have hz : AEStronglyMeasurable Z (measure a b) := by
    rw [hμ]
    exact H.control.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
  have hb := six_slab hab hm
  dsimp only at hb
  simpa only [eLpNorm_comp_measurePreserving hh hu,eLpNorm_comp_measurePreserving hz hu] using hb

theorem time_increment (H : Data (strip a b) direction h Z) (x : Plane)
    (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    |h (t,x)-h (s,x)| ≤ ∫ u in Icc s t, Z (u,x) := by
  refine H.increment (l := fun u => (u,x)) 0
    (fun u => (hasDerivAt_id' u).prodMk (hasDerivAt_const u x))
    (fun _ hu => ⟨Icc_subset_Icc hs ht hu,trivial⟩) ?_ hst
  rw [strip,interior_prod_eq,interior_Icc,interior_univ]
  exact fun _ hu => ⟨Ioo_subset_Ioo hs ht hu,trivial⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem whole_array {F : Domain 3 → E} (hf : ContDiff ℝ 1 F) :
    eLpNorm F 6 volume ≤ eLpNorm F 2 volume + 4 * eLpNorm (Sobolev.classicalGradient F) 2 volume := by
  have hh := whole (array axis hf.continuous.continuousOn
    (hf.continuous_fderiv one_ne_zero).continuousOn
    (fun x _ => (hf.differentiable one_ne_zero x).hasFDerivAt))
  simp only [eLpNorm_norm] at hh
  exact hh

theorem strip_array {F : Product → E} {D : Product → Product →L[ℝ] E}
    (hab : 1 ≤ b-a) (hf : ContinuousOn F (strip a b)) (hc : ContinuousOn D (strip a b))
    (hd : ∀ x ∈ interior (strip a b), HasFDerivAt F (D x) x) :
    eLpNorm F 6 (measure a b) ≤ eLpNorm F 2 (measure a b) +
      4 * eLpNorm (gradient direction D) 2 (measure a b) := by
  simpa only [eLpNorm_norm] using strip_six hab (array direction hf hc hd)

end Curvature.Sharp.ScalarStrip
