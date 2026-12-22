import Curvature.Initial.OverlapSpatial.Test

/-!
# One size threshold for every spatial order

Fix two radii strictly between the outer radius and the target radius,
and take the two smallness thresholds there. For higher orders use an
arbitrary intermediate radius. The nonlinear flag has become zero,
so shrinking the radius never forces the input size to shrink.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.OverlapSpatial
open Parabolic.Interior (Event Q D Elliptic)
open Parabolic.Interior.Mixed (Letter Word jet clocks order)
open Parabolic.Graph (Field Ambient Label Plane)
open SpatialRemainders (Graph Coef Source MatrixCoef matrixLength entry length flag
  direction Y B P der Index)
open OverlapCylinder (ℓ ell_pos)
open Sobolev (directional)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {M K L η r R : ℝ} {Λ : ℕ → ℝ} {m n : ℕ}

theorem step (hr : 0 < r) (hrR : r < R) (hR : R ≤ ℓ)
    (hm : 1 ≤ m) (hk : 1 ≤ K) (hl : 1 ≤ Λ (m+1)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ δ ∈ Ioc (0:ℝ) 1, ∀ h : Problem M Λ,
      h.Spatial R m K → flag (m+1) * h.η ≤ δ → h.Spatial r (m+1) C := by
  have hb : 1 ≤ buffer K (Λ (m+1)) (m+1) := hk.trans (le_max_left ..)
  obtain ⟨C,_,δ,hδ,he⟩ := Parabolic.Interior.estimate.{0} hr hrR hb
  refine ⟨max C K,hk.trans (le_max_right ..),δ,hδ,fun h hsp hs x hx i hi => ?_⟩
  have hx' := Parabolic.Interior.subset h.z hr.le hrR.le hx
  rcases Nat.eq_or_lt_of_le hi with rfl|hi'
  · rw [h.p.array_succ _ (h.inside (Parabolic.Interior.subset h.z hr.le
      (hrR.le.trans hR) hx))]
    exact (he (h.test (hr.trans hrR) hR hm hk hl hsp) hs x hx).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) h.size.1.le)
  exact (hsp x hx' i (by omega)).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) h.size.1.le)

theorem higher (hl : ∀ i, 1 ≤ Λ i) (hR : R ≤ ℓ) {δ : ℝ} (hk : 1 ≤ K)
    (h₃ : ∀ h : Problem M Λ, h.η ≤ δ → h.Spatial R 3 K)
    (n : ℕ) (hr : 0 < r) (hrR : r < R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ h : Problem M Λ, h.η ≤ δ → h.Spatial r (n+3) C := by
  induction n generalizing r with
  | zero =>
    exact ⟨K,hk,fun h hs x hx => h₃ h hs x (Parabolic.Interior.subset h.z hr.le hrR.le hx)⟩
  | succ n ih =>
    let s := (r+R)/2
    have hrs : r < s := by unfold s; linarith
    have hsR : s < R := by unfold s; linarith
    obtain ⟨B,hb,hb'⟩ := ih (hr.trans hrs) hsR
    obtain ⟨C,hc,_,ht,hstep⟩ := step (M := M) (m := n+3) hr hrs (hsR.le.trans hR)
      (by omega) hb (hl _)
    refine ⟨C,hc,fun h hs => hstep h (hb' h hs) ?_⟩
    rw [flag,if_neg (by omega),zero_mul]
    exact ht.1.le

theorem spatial (hm : 1 ≤ M) (hl : ∀ i, 1 ≤ Λ i) :
    ∃ δ ∈ Ioc (0:ℝ) 1, ∀ n : ℕ, ∃ C : ℝ, 1 ≤ C ∧
      ∀ h : Problem M Λ, h.η ≤ δ → h.Spatial (ℓ/2) n C := by
  have he := ell_pos
  obtain ⟨B,hb,b,heb,h₂⟩ := step (M := M) (m := 1) (r := 7*ℓ/8) (R := ℓ)
    (by positivity) (by linarith) le_rfl le_rfl hm (hl _)
  obtain ⟨C,hc,c,hec,h₃⟩ := step (M := M) (m := 2) (r := 3*ℓ/4) (R := 7*ℓ/8)
    (by positivity) (by linarith) (by linarith) (by norm_num) hb (hl _)
  have ht (h : Problem M Λ) (hs : h.η ≤ min b c) : h.Spatial (3*ℓ/4) 3 C := by
    refine h₃ h (h₂ h h.base ?_) ?_
    · simpa [flag] using (le_min_iff.mp hs).1
    · simpa [flag] using (le_min_iff.mp hs).2
  refine ⟨min b c,⟨lt_min heb.1 hec.1,(min_le_left ..).trans heb.2⟩,fun n => ?_⟩
  obtain ⟨D,hD,ht'⟩ := higher hl (by linarith : 3*ℓ/4 ≤ ℓ) hc ht n
    (by positivity : 0 < ℓ/2) (by linarith)
  exact ⟨D,hD,fun h hs x hx i hi => ht' h hs x hx i (by omega)⟩

end Curvature.Initial.OverlapSpatial
