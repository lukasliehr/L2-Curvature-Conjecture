import Curvature.Strategy.FaceRecords.Angular.Face

/-!
# The first angular estimates of a face record

`st:fd152-4:angular`. The constants of the face records determine a threshold for `η` and a constant
`C_A`. Below the threshold all the first angular estimates hold on every face in the angular labels
with right sides at most `C_A η`, except for the fixed bound on `W`. The same norms in the graph
labels cost at most the factor `D` in `S` and are equal for the other norms. On measurable parts of
a face all norms use essential suprema. On the full face the norms of `W` and `p` and the time
maxima of the observer norm of `DW` are pointwise.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Manifold Topology Matrix.Norms.L2Operator
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere planeAt)
open Initial.Annulus (CutoffInput Parameters)
open Optical
open Optical.AngularGeometry (ChartNorm)
open Optical.FixedFace (FaceDirection TurnLength)
open Optical.NormalData (Event Sign)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

/-- The four displays of the first angular estimates for norms `M`, with the bound `C` for `W` and
the bound `e` for the other rows. -/
structure AngularRows (M : ChartNorm → TurnLength → ℝ≥0∞) (C e : ℝ) : Prop where
  normal : M .top .W ≤ ENNReal.ofReal C
  fields : M .S .C + M .S .Z + M .S .chi + M .S .zeta + M .S .DW + (M .S .slope + M .S .rate) +
    (M .two .LC + M .two .LZ) ≤ ENNReal.ofReal e
  lapse : M .S .aP + M .S .aV + M .S .Vb + M .S .Bb + M .S .d ≤ ENNReal.ofReal e
  rays : M .top .p + M .Q .rate + M .Q .LW ≤ ENNReal.ofReal e

theorem AngularRows.congr {M M' : ChartNorm → TurnLength → ℝ≥0∞} {C e : ℝ}
    (h : AngularRows M C e) (he : ∀ N m, M' N m = M N m) : AngularRows M' C e := by
  obtain rfl : M' = M := funext fun N => funext fun m => he N m
  exact h

namespace FaceChart
variable {S Λ : ℝ} {T : Dispersive.Rays.TransportedDatum S} {σ : Sign} {θ : Sphere}
    (C : FaceChart T σ θ) {c : ℝ}

/-- Every point of the face lies in the chart. -/
theorem exists_point {q : Event} (hq : q ∈ faceSet T σ θ c S) :
    ∃ y : ℝ × R₂, y.1 ∈ Icc 0 S ∧ C.face c y = q := by
  obtain ⟨t,x⟩ := q
  refine ⟨(t,(C.inverse (t,x)).2),hq.1,Prod.ext rfl ?_⟩
  change C.X (t,(c,(C.inverse (t,x)).2)) = x
  rw [← (C.inverse_fst hq.1 x).trans hq.2]
  exact C.slices.left t hq.1 x

/-- For a nonnegative magnitude continuous on the face the essential norm `S` is the norm of the
pointwise time maxima. -/
theorem maxNorm_restricted {m : Event → ℝ} (hm : ContinuousOn m (faceSet T σ θ c S))
    (h0 : ∀ q, 0 ≤ m q) : C.maxNorm c S m = C.restricted c univ .S m := by
  rw [C.maxNorm_eq T.pos.le le_rfl hm,FixedFace.Traces.Labels.mixed_eq (.inl T.pos.ne'),
    ← ChartNorm.S_field (w := C.bulkDensity c),restricted,indicator_univ]
  refine ChartNorm.congr _ (ChartNorm.ae_chart fun y hy => ?_)
  rw [magnitude,indicator_of_mem hy]
  exact Real.enorm_of_nonneg (h0 _)

end FaceChart

variable {S d : ℝ} {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Parameters A} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold}
    {z : Sizes} {k : RecordConstants}

namespace FaceRecords
variable {I : Inputs P D hs S d z} (F : FaceRecords k I) (hz : z.η ≤ k.angularThreshold)
    (σ : Sign) (θ : Sphere) (v : ℝ) {w : planeAt θ} (hw : ‖w‖ = 1)

local notation "𝓙" => F.angularFace hz σ θ v hw
local notation "𝓐" => F.labels.angularChart σ θ
local notation "𝓖" => F.labels.graphChart σ θ

theorem length_faceSet (m : TurnLength) :
    ContinuousOn ((𝓙).length m) (faceSet I.transported σ θ v S) :=
  ((𝓙).length_continuousOn m).mono fun _ hq => ⟨hq.1,mem_univ _⟩

theorem magnitude_measurable (m : TurnLength) : Measurable ((𝓐).magnitude v ((𝓙).length m)) := by
  rw [← F.angularFace_magnitude hz σ θ v hw m]
  exact (𝓙).magnitude_measurable m

/-- The norms on a part of the face in the graph labels are bounded by the norms on the full face in
the angular labels, with the factor `D` for `S`. -/
theorem graph_le (B : Set (ℝ × R₂)) (N : ChartNorm) (m : TurnLength) :
    (𝓖).restricted v B N ((𝓙).length m) ≤ ENNReal.ofReal k.chart * (𝓙).norm univ N m ∧
      (N ≠ .S → (𝓖).restricted v B N ((𝓙).length m) ≤ (𝓙).norm univ N m) := by
  have h := F.comparison.restricted_comparison σ θ v (F.magnitude_measurable hz σ θ v hw m)
    .univ N
  have h₁ : (𝓖).restricted v B N ((𝓙).length m) ≤ (𝓖).restricted v univ N ((𝓙).length m) :=
    FaceChart.restricted_mono (subset_univ B) N _
  rw [F.angularFace_norm hz σ θ v hw]
  exact ⟨h₁.trans h.1,fun hN => h₁.trans (h.2 hN).le⟩

end FaceRecords

/-- **Lemma** `st:fd152-4:angular`. The constant `C_A` and the positive threshold
`a = k.angularThreshold` depend on the constants of the face records only. For every record with `η`
below the threshold, every sign, angle, level and round unit vector `w`, the magnitudes of the
angular derivatives of the increasing phase satisfy the first angular estimates on every part `B` of
the face in the angular labels and in the graph labels, with right sides `C_A η` and the bound `C_A`
for `W`. The norms of a measurable part in the two labels agree except for `S`, which costs at most
the factor `D`, and representatives of the part modulo null sets give the same norms. On the full
face the bounds of `W = d_ωV[w]`, `p = d_ωb[w]` and of the observer norm of `DW` hold pointwise. The
identities of `W` and `p` are `FaceRecords.angularFace_W` and `FaceRecords.angularFace_p`. -/
theorem first_angular (k : RecordConstants) : 0 < k.angularThreshold ∧ ∃ C_A : ℝ, 1 ≤ C_A ∧
    ∀ {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
      {p : Parameters A} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold}
      {S d : ℝ} {z : Sizes} {I : Inputs P D hs S d z} (F : FaceRecords k I)
      (hz : z.η ≤ k.angularThreshold) (σ : Sign) (θ : Sphere) (v : ℝ) {w : planeAt θ}
      (hw : ‖w‖ = 1),
      (∀ B : Set (ℝ × R₂), AngularRows (fun N m => (F.labels.angularChart σ θ).restricted v B N
        ((F.angularFace hz σ θ v hw).length m)) C_A (C_A * z.η)) ∧
      (∀ B : Set (ℝ × R₂), AngularRows (fun N m => (F.labels.graphChart σ θ).restricted v B N
        ((F.angularFace hz σ θ v hw).length m)) C_A (C_A * z.η)) ∧
      (∀ B : Set (ℝ × R₂), NullMeasurableSet B (Sharp.slab S) → ∀ N m,
        (F.labels.graphChart σ θ).restricted v (F.labels.strip σ θ v ⁻¹' B) N
            ((F.angularFace hz σ θ v hw).length m) ≤ ENNReal.ofReal k.chart *
          (F.labels.angularChart σ θ).restricted v B N ((F.angularFace hz σ θ v hw).length m) ∧
        (N ≠ .S → (F.labels.graphChart σ θ).restricted v (F.labels.strip σ θ v ⁻¹' B) N
            ((F.angularFace hz σ θ v hw).length m) =
          (F.labels.angularChart σ θ).restricted v B N ((F.angularFace hz σ θ v hw).length m))) ∧
      pointSup I.transported σ θ v S ((F.angularFace hz σ θ v hw).length .W) ≤
        ENNReal.ofReal C_A ∧
      (F.labels.graphChart σ θ).maxNorm v S ((F.angularFace hz σ θ v hw).length .observer) +
        pointSup I.transported σ θ v S ((F.angularFace hz σ θ v hw).length .p) ≤
          ENNReal.ofReal (C_A * z.η) := by
  obtain ⟨M,hM,h⟩ := FixedFace.broad_transfer k.size k.normal k.one_size k.one_normal
  have hK := k.one_size
  have hD := k.one_chart
  have hb := k.one_broad
  have hKM : 2 ≤ k.size + M := by linarith
  have hs : 3 ≤ k.chart + 1 + k.broad := by linarith
  set N₀ := k.size + M with hN₀
  set s := k.chart + 1 + k.broad with hsd
  refine ⟨k.angularThreshold_pos,64 * N₀ * s,by nlinarith,?_⟩
  intro c A p P D hs' S d z I F hz σ θ v w hw
  set J := F.angularFace hz σ θ v hw with hJ
  have hη := z.η_mem.1
  have hl₀ := (k.angularSizes hz).mem.1
  have hl := z.second_le
  have hr := F.angularFace_raySum hz σ θ v hw
  have hc := F.angularFace_cap hz σ θ v hw
  obtain ⟨-,h₂,h₃,-,-⟩ := h J hc univ
  have rows (B : Set (ℝ × R₂)) := h J hc B
  have hray (B : Set (ℝ × R₂)) := (rows B).2.2.2.2 k.broad (zero_le_one.trans hb) hr
  -- the numerical comparisons
  have e₀ {x : ℝ} (hx₀ : 0 ≤ x) (hx : x ≤ 2 * N₀ * s) : x * z.second ≤ 64 * N₀ * s * z.η := by
    calc x * z.second ≤ x * (32 * z.η) := mul_le_mul_of_nonneg_left hl hx₀
      _ ≤ 2 * N₀ * s * (32 * z.η) := mul_le_mul_of_nonneg_right hx (by positivity)
      _ = 64 * N₀ * s * z.η := by ring
  have m₁ : k.chart * M ≤ s * M := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have m₂ : (1 + k.broad) * M ≤ s * M := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have m₃ : (1 + k.broad) * k.size ≤ s * k.size :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have m₄ : 1 * M ≤ s * M := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have m₅ : 0 ≤ s * k.size := mul_nonneg (by linarith) (by linarith)
  have m₆ : 0 ≤ s * M := mul_nonneg (by linarith) (by linarith)
  have m₇ : N₀ * s = s * k.size + s * M := by rw [hN₀]; ring
  have e₁ : 2 * k.size ≤ 64 * N₀ * s := by nlinarith
  have e₂ : k.chart * (M * z.second) ≤ 64 * N₀ * s * z.η := by
    rw [← mul_assoc]
    exact e₀ (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have e₃ : M * z.second ≤ 64 * N₀ * s * z.η := e₀ (by linarith) (by linarith)
  have e₄ : M * (z.second + k.broad * z.second) ≤ 64 * N₀ * s * z.η := by
    refine le_trans (le_of_eq (by ring)) (e₀ (x := (1 + k.broad) * M)
      (mul_nonneg (by linarith) (by linarith)) (by linarith))
  have e₅ : k.chart * (M * z.second) + 2 * k.size * (z.second + k.broad * z.second) ≤
      64 * N₀ * s * z.η := by
    refine le_trans (le_of_eq (by ring)) (e₀ (x := k.chart * M + 2 * ((1 + k.broad) * k.size))
      (add_nonneg (mul_nonneg (by linarith) (by linarith))
        (mul_nonneg zero_le_two (mul_nonneg (by linarith) (by linarith)))) (by linarith))
  -- the rows on a part of the face in the angular labels
  have hrows (B : Set (ℝ × R₂)) : AngularRows (fun N m => J.norm B N m) (64 * N₀ * s)
      (64 * N₀ * s * z.η) := by
    obtain ⟨r₁,r₂,r₃,-,-⟩ := rows B
    exact ⟨r₁.trans (ENNReal.ofReal_le_ofReal e₁),r₂.trans (ENNReal.ofReal_le_ofReal e₃),
      r₃.trans (ENNReal.ofReal_le_ofReal e₃),(hray B).trans (ENNReal.ofReal_le_ofReal e₄)⟩
  have hgraph (B : Set (ℝ × R₂)) : AngularRows (fun N m => (F.labels.graphChart σ θ).restricted v B
      N (J.length m)) (64 * N₀ * s) (64 * N₀ * s * z.η) := by
    have hg := F.graph_le hz σ θ v hw B
    obtain ⟨-,r₂,r₃,-,-⟩ := rows univ
    have hS : AngularRows (fun N m => J.norm univ N m) (64 * N₀ * s)
        (64 * N₀ * s * z.η) := hrows univ
    have hm {x : ℝ≥0∞} (hx : x ≤ ENNReal.ofReal (M * z.second)) :
        ENNReal.ofReal k.chart * x ≤ ENNReal.ofReal (64 * N₀ * s * z.η) := by
      refine (mul_le_mul_right hx _).trans ?_
      rw [← ENNReal.ofReal_mul (zero_le_one.trans hD)]
      exact ENNReal.ofReal_le_ofReal e₂
    refine ⟨((hg _ _).2 (by simp)).trans hS.normal,?_,?_,?_⟩
    · refine le_trans ?_ (hm r₂)
      simp only [mul_add]
      gcongr <;> exact (hg _ _).1
    · refine le_trans ?_ (hm r₃)
      simp only [mul_add]
      gcongr <;> exact (hg _ _).1
    · refine le_trans ?_ hS.rays
      gcongr <;> exact (hg _ _).2 (by simp)
  refine ⟨fun B => (hrows B).congr fun N m => (F.angularFace_norm hz σ θ v hw B N m).symm,hgraph,
    fun B hB N m => F.comparison.restricted_comparison σ θ v
      (F.magnitude_measurable hz σ θ v hw m) hB N,?_,?_⟩
  · refine iSup₂_le fun q hq => ENNReal.ofReal_le_ofReal ?_
    rw [abs_of_nonneg (J.length_nonneg _ _)]
    have h₄ := (J.W_le (q := q) ⟨hq.1,mem_univ _⟩).trans J.sqrt_le
    linarith
  · have hc' : J.capNorm ⊤ .p ≤ ENNReal.ofReal (k.size * z.second) := le_self_add.trans hc
    have hp : pointSup I.transported σ θ v S (J.length .p) ≤
        ENNReal.ofReal (2 * k.size * (z.second + k.broad * z.second)) := by
      refine iSup₂_le fun q hq => ENNReal.ofReal_le_ofReal ?_
      obtain ⟨y,hy,rfl⟩ := (F.labels.angularChart σ θ).exists_point hq
      rw [abs_of_nonneg (J.length_nonneg _ _),← F.angularFace_point hz σ θ v hw hy]
      exact J.lapse_point (mul_nonneg (zero_le_one.trans hb) hl₀) hr hc' ⟨hy,mem_univ _⟩
    have hd : (F.labels.graphChart σ θ).maxNorm v S (J.length .observer) ≤
        ENNReal.ofReal (k.chart * (M * z.second)) := by
      rw [(F.labels.graphChart σ θ).maxNorm_restricted (F.length_faceSet hz σ θ v hw .observer)
        (J.length_nonneg .observer)]
      refine ((F.graph_le hz σ θ v hw univ .S .observer).1).trans ?_
      rw [ENNReal.ofReal_mul (zero_le_one.trans hD)]
      refine mul_le_mul_right (((J.norm_mono (A := univ) (N := .S) fun q hq =>
        J.observer_le hq).trans ?_).trans h₂) _
      exact (le_add_self.trans le_self_add).trans le_self_add
    refine (add_le_add hd hp).trans ?_
    rw [← ENNReal.ofReal_add (mul_nonneg (by linarith) (mul_nonneg (by linarith) hl₀))
      (mul_nonneg (by linarith) (add_nonneg hl₀ (mul_nonneg (by linarith) hl₀)))]
    exact ENNReal.ofReal_le_ofReal e₅

end Curvature.Strategy.Provisional
