import Curvature.Registration.GaugeUniqueness.Basic

/-!
# Admissibility and scalar-wave data at the cap

For `st:registration:gauge-uniqueness`, applying the block signature
lemma to the inverse exchanges the hypotheses on the metric entries
with the needed ones on its inverse. Restrict to a compact thickening
and take its metric image as the coefficient region.
-/

open Filter Module Set Metric
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Registration.Gauge

open Einstein
open Sobolev (axis Domain)


def Clock (O : Set X) (g : Field) := ∀ x ∈ O, scalarWave g (coordinate 0) x = 0

/-- Conditions on one of the two metrics. The spacelike and timelike
tests are only needed at the cap, and imply the required signature there. -/
structure Datum (O : Set X) (b r : ℝ) (g : Field) : Prop where
  openSet : IsOpen O
  contains : cap b r ⊆ O
  smooth : ContDiffOn ℝ ∞ g O
  units : MapsTo g O regular
  vacuum : ∀ x ∈ O, x 0 < b → Chart.ricci (metric g) x = 0
  time : ∀ x ∈ cap b r, (g x).val 0 0 < 0
  space : ∀ x ∈ cap b r, (spatial (g x).val).PosDef

/-- Harmonic functions before taking a joint inverse. The flag A
requests the exact clock on the whole open set. -/
structure Coordinates (O : Set X) (b r : ℝ) (g : Field) (A : Prop) (U : Set X) (Z : X → X) : Prop where
  openSet : IsOpen U
  contains : cap b r ⊆ U
  subset : U ⊆ O
  smooth : ContDiffOn ℝ ∞ Z U
  waves : ∀ x ∈ U, ∀ i, scalarWave g (fun y => Z y i) x = 0
  initial : ∀ y, point b y ∈ U → Z (point b y) = point 0 y ∧
    fderiv ℝ Z (point b y) (axis 0) = axis 0
  clock : A → ∀ x ∈ U, Z x 0 = x 0 - b

variable {O U : Set X} {g : Field} {b r : ℝ} {x : X}

theorem Datum.admissible_on (h : Datum O b r g) (hx : x ∈ cap b r) : g x ∈ admissible := by
  have hu : IsUnit (g x).val := h.units (h.contains hx)
  have he := Matrix.nonsing_inv_nonsing_inv _ ((g x).val.isUnit_iff_isUnit_det.mp hu)
  have h₀ : (g x).val⁻¹⁻¹ 0 0 < 0 := by rw [he]; exact h.time x hx
  have hs : (spatial (g x).val⁻¹⁻¹).PosDef := by rw [he]; exact h.space x hx
  have H := signature (Einstein.symm (g x)).inv
    (Matrix.isUnit_nonsing_inv_iff.mpr hu) h₀ hs
  exact ⟨hu,H.2.2⟩

theorem Datum.region (h : Datum O b r g) (hr : 0 < r) :
    ∃ (V : Set X) (K : Region), IsOpen V ∧ cap b r ⊆ V ∧ V ⊆ O ∧ MapsTo g V K.carrier := by
  have hc := cap_compact b r
  have ho := h.smooth.continuousOn.isOpen_inter_preimage h.openSet isOpen_admissible
  have hs : cap b r ⊆ O ∩ g ⁻¹' admissible :=
    fun _ hx => ⟨h.contains hx,h.admissible_on hx⟩
  obtain ⟨δ,hδ,hd⟩ := hc.exists_cthickening_subset_open ho hs
  let V := thickening δ (cap b r)
  have hi : cap b r ⊆ V := self_subset_thickening hδ _
  have hv : V ⊆ cthickening δ (cap b r) := thickening_subset_cthickening _ _
  have hn : (cap b r).Nonempty :=
    ⟨point b 0,cap_point.mpr (mem_closedBall_self hr.le)⟩
  let K : Region :=
    ⟨g '' cthickening δ (cap b r), (hn.mono (hi.trans hv)).image _,
      hc.cthickening.image_of_continuousOn
        (h.smooth.continuousOn.mono (hd.trans inter_subset_left)),
      image_subset_iff.mpr (hd.trans inter_subset_right)⟩
  exact ⟨V,K,isOpen_thickening,hi,hv.trans (hd.trans inter_subset_left),
    fun _ hx => mem_image_of_mem g (hv hx)⟩

def shift (b : ℝ) (x : X) := x + b • axis 0

theorem smooth_shift (b : ℝ) : ContDiff ℝ ∞ (shift b) := contDiff_id.add contDiff_const

theorem shift_point (b t : ℝ) (y : Domain 3) : shift b (point t y) = point (t+b) y := by
  ext i
  cases i using Fin.cases <;> simp [shift,axis]

theorem shift_neg (b : ℝ) (x : X) : shift b (shift (-b) x) = x := by simp [shift]

theorem wave_translate (g : Field) (f : X → ℝ) (b : ℝ) (x : X) :
    scalarWave (g ∘ shift b) f (shift (-b) x) =
      scalarWave g (f ∘ shift (-b)) x := by
  have hh (i : Fin 4) :
      fderiv ℝ (fun y => fderiv ℝ (f ∘ shift (-b)) y (axis i)) x =
      fderiv ℝ (fun y => fderiv ℝ f y (axis i)) (shift (-b) x) := by
    simp only [Function.comp_def,shift,fderiv_comp_add_right]
    exact fderiv_comp_add_right (𝕜 := ℝ) (f := fun z => fderiv ℝ f z (axis i)) (x := x) (-b • axis 0)
  have hj : jet (g ∘ shift b) (shift (-b) x) = jet g x := by
    funext i
    simp only [jet,Function.comp_def,shift,fderiv_comp_add_right]
    exact congrArg (fun z => fderiv ℝ g z (axis i)) (shift_neg b x)
  have hf : fderiv ℝ (f ∘ shift (-b)) x = fderiv ℝ f (shift (-b) x) := fderiv_comp_add_right _
  simp only [scalarWave,hh,hj,hf,Function.comp_apply,shift_neg]

end Curvature.Registration.Gauge
