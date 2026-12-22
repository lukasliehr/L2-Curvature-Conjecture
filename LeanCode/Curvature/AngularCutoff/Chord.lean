import Curvature.AngularCutoff.Chord.Density
import Curvature.Initial.RoundCaps

/-!
# Chord coordinates on the round sphere

Lemma `st:fm149-1:chord`. Off the null half great circle through the
poles, angle and azimuth are coordinates on the sphere, for any centre and
any orthonormal basis of its orthogonal plane. The surface measure is
`sin θ dθ dφ` and `s ds dφ` in the angle `θ` and the chord length `s`.
Caps are balls for the chordal distance.
-/

open Filter MeasureTheory Metric Set Module
open scoped ENNReal Real RealInnerProductSpace Topology ContDiff
noncomputable section

namespace Curvature.AngularCutoff.Chord
open Angular (Sphere Space σ planeAt roundAngle)
open Initial.CapArea (Frame)

variable {α : Sphere}

/-- Each point off the omitted set has exactly one pair of coordinates in the
open rectangle. They are the angle from the centre and the azimuth. -/
theorem coordinates (E : Frame α) {w : Sphere} (hw : w ∈ (omitted E)ᶜ) {p : ℝ × ℝ} :
    p ∈ rectangle ∧ angular E p = w ↔ p = (roundAngle α w, azimuth E w) := by
  constructor
  · rintro ⟨hp, rfl⟩
    exact ((angularChart E).left_inv hp).symm
  · rintro rfl
    exact angular_coordinates E hw

/-- The chord length of a point is the first chord coordinate. -/
theorem chord_coordinates (E : Frame α) {w : Sphere} (hw : w ∈ (omitted E)ᶜ) :
    (‖w.val - α.val‖, azimuth E w) ∈ chordRectangle ∧
      chordal E (‖w.val - α.val‖, azimuth E w) = w := by
  obtain ⟨hp, he⟩ := angular_coordinates E hw
  have hs : ‖w.val - α.val‖ = 2 * Real.sin (roundAngle α w / 2) := by
    rw [norm_sub_rev, Angular.chord_eq]
  have h₁ : toChord (roundAngle α w, azimuth E w) ∈ chordRectangle :=
    toChord_bijective.mapsTo hp
  have h₂ := chordal_angle E (p := (roundAngle α w, azimuth E w)) (Ioo_subset_Icc_self hp.1)
  rw [toChord] at h₁
  rw [hs]
  exact ⟨h₁, h₂.trans he⟩

/-- Open and closed chord caps of any radius `q ≥ 0`. -/
theorem caps (α : Sphere) {q : ℝ} (hq : 0 ≤ q) :
    σ (ball α q) = ENNReal.ofReal (π * min (q ^ 2) 4) ∧
    σ (closedBall α q) = ENNReal.ofReal (π * min (q ^ 2) 4) := by
  have h : min q 2 ^ 2 = min (q ^ 2) 4 := by
    rcases le_total q 2 with h | h
    · rw [min_eq_left h, min_eq_left (by nlinarith)]
    · rw [min_eq_right h, min_eq_right (by nlinarith)]
      norm_num
  rw [← h]
  exact Initial.CapArea.caps α hq

/-- The angle is at most `π/2` times the chord, including at both endpoints. -/
theorem angle_le (α w : Sphere) : roundAngle α w ≤ π / 2 * ‖w.val - α.val‖ := by
  simpa only [Subtype.dist_eq, dist_eq_norm] using Initial.RoundCaps.dist_le α w

/-- Chord coordinates on the round sphere, with every assertion of the lemma. -/
theorem chord (E : Frame α) :
    (σ (omitted E) = 0 ∧ omitted E = (fun θ => angular E (θ, 0)) '' Icc 0 π) ∧
    (∀ p ∈ rectangle, roundAngle α (angular E p) = p.1 ∧ azimuth E (angular E p) = p.2 ∧
      ‖(angular E p).val - α.val‖ = 2 * Real.sin (p.1 / 2)) ∧
    angleMeasure.map (angular E) = σ ∧ chordMeasure.map (chordal E) = σ ∧
    angleMeasure.map toChord = chordMeasure ∧
    (∀ q : ℝ, 0 ≤ q → σ (ball α q) = ENNReal.ofReal (π * min (q ^ 2) 4) ∧
      σ (closedBall α q) = ENNReal.ofReal (π * min (q ^ 2) 4)) ∧
    ∀ w : Sphere, roundAngle α w ≤ π / 2 * ‖w.val - α.val‖ :=
  ⟨⟨omitted_null E, omitted_eq E⟩,
    fun _ hp => ⟨angular_angle E (Ioo_subset_Icc_self hp.1), azimuth_angular E hp,
      angular_dist E (Ioo_subset_Icc_self hp.1)⟩,
    angle_density E, chord_density E, density_change, fun _ hq => caps α hq, angle_le α⟩

end Curvature.AngularCutoff.Chord
