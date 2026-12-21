import Curvature.Registration.SmallGraph.PastFace

/-!
# Small graphs from a common acceleration bound

Lemma 1.23 (`st:fe001-1:graphs`). The time is the explicit positive
`delta a ε A B`. The Lorentzian and vacuum conditions are on the
actual open cylinder. The first and second forms on its zero level
are pulled back along the terminal chart, and the geometric isometry
is constructed on the past side of that level.
-/

open Filter Module Set IsManifold Manifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.SmallGraph

open Harmonic (X)
open Temporal (Leaf inclusion)
open Scalar (Target)
open Einstein.Cap (Half Face)

local notation "S" => 𝓘(ℝ,X)
local notation "I" => (𝓡∂ 4)
local notation "D₄" => 𝓘(ℝ,Target)
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace Half M]
    [TopologicalSpace N] [ChartedSpace X N]
    {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}
    [IsManifold I ∞ M] [IsManifold S ∞ N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] {T : ℝ} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {h : Physical I g J t F 0 T γ} {c : J}

open Metric
open Einstein (point spacePart)
open Sobolev (axis)

variable {e : OpenPartialHomeomorph (Leaf J t c) X} {a ε A B : ℝ}

theorem terminal_matching (hs : h.Smooth) (hz : h.Vacuum) (htop : c.val = T)
    {V : Opens Target} {R : Reference V} (ha : 0 < a) (hv : R.V = cylinder a 6)
    (hy : ⇑R.y = Subtype.val) (hu : R.y.source = univ)
    (ht : ∀ q, R.o.future q (axis 0)) (hr : R.metric.toSmoothMetric.Vacuum)
    (hat : e ∈ maximalAtlas S ∞ (Leaf J t c)) (he : e.target = ball 0 5)
    (h₁ : ∀ q ∈ e.source, inducedField S D₄ (R.zeroLevel ∘ e) R.g q =
      inducedField S I (inclusion J t c) g q)
    (h₂ : ∀ q ∈ e.source, inducedField S D₄ (R.zeroLevel ∘ e) R.k q = h.second c q) :
    ∃ (W : Set M) (Φ : M → V), IsometryOn I D₄ g R.g W Φ ∧ MapsTo Φ W R.y.source ∧
      (∀ p ∈ W, ∀ v, h.orientation.future p v → R.o.future (Φ p) (mfderiv I D₄ Φ p v)) ∧
      (∀ x ∈ closedBall (0:X) 4, (e.symm x).val ∈ W) ∧
      (∀ q ∈ e.source, q.val ∈ W → Φ q.val = R.zeroLevel (e q) ∧
        mfderiv I D₄ Φ q.val (normal I g t q.val) = R.T (Φ q.val)) := by
  have hp : ∀ q ∈ e.source, ∀ v, v ≠ 0 →
      0 < inducedField S D₄ (R.zeroLevel ∘ e) R.g q v v := by
    intro q hq v hv
    rw [h₁ q hq]
    exact (h.slice_riemannian c).positive q v hv
  letI : T2Space Half := Topology.IsEmbedding.subtypeVal.t2Space
  letI : T2Space (Past.region V) := Topology.IsEmbedding.subtypeVal.t2Space
  let d := Past.face ha hv he hy hu hat ht hr hp
  exact same_side_match hs hz htop he h₁ h₂ d Past.into (Past.isometry R.g)
    (fun _ _ => by rw [hu]; exact mem_univ _) (fun _ _ h => h)
    (Past.into_label ha hv he hy) (fun _ => Past.field_push R _)
    (Past.face_metric ha hv he hy hu hat ht hr hp) (Past.face_second ha hv he hy hu hat ht hr hp)

def modelField (a : ℝ) (G : Target → Chart.Form Target) : BilinearField D₄ (openCylinder a) :=
  fun q => G q.val

/-- Only the lower spatial block bound is needed. The time row and
the spatial quadratic inequality express the block assumptions without
choosing a second matrix representative. -/
theorem small_graphs (ha : 0 < a) (hε : 0 < ε) (hA : 0 ≤ A) (hB : 1 ≤ B)
    (hs : h.Smooth) (hz : h.Vacuum) (htop : c.val = T)
    (ht : T ≤ delta a ε A B) (hl : ∀ p, Curvature.lapse I g t p ≤ 1)
    (hb : ∀ p, Real.sqrt (g p (acceleration h p) (acceleration h p)) ≤ A)
    {G : Target → Chart.Form Target} (hg : IsLorentzian D₄ (modelField a G))
    (ho : DivCurl.TimeOrientation D₄ (modelField a G))
    (hf : ∀ q, ho.future q (axis 0))
    (hsp : ∀ q : openCylinder a, ∀ w : Target, w 0 = 0 → w ≠ 0 → 0 < G q.val w w)
    (hV : hg.toSmoothMetric.Vacuum)
    (hm : ∀ y ∈ cylinder a 6, ‖G y‖ ≤ 8) (hn : ∀ y ∈ cylinder a 6, ‖(G y).inverse‖ ≤ 8)
    (hd : ∀ y ∈ cylinder a 6, entryLength (fderiv ℝ G y) ≤ B)
    (hc : ∀ y ∈ cylinder a 6, ‖G y - G (point 0 (spacePart y))‖ ≤ 1/100)
    (hr : ∀ y ∈ cylinder a 6, y 0 = 0 → ∀ w, G y (axis 0) w = -w 0)
    (hlow : ∀ y ∈ cylinder a 6, y 0 = 0 → ∀ w : Target, w 0 = 0 → ‖w‖ ^ 2 / 4 ≤ G y w w)
    (hat : e ∈ maximalAtlas S ∞ (Leaf J t c)) (he : e.target = ball 0 5) :
    let R := IdentityChart.model (origin ha) hg ho hf hsp hV
    (∀ q ∈ e.source, inducedField S D₄ (R.zeroLevel ∘ e) R.g q =
      inducedField S I (inclusion J t c) g q) →
    (∀ q ∈ e.source, inducedField S D₄ (R.zeroLevel ∘ e) R.k q = h.second c q) →
    Conclusion h (cylinder a 6) G e ε := by
  intro R h₁ h₂
  have hv : R.V = cylinder a 6 := IdentityChart.target (origin ha)
  have heq : EqOn R.G G (cylinder a 6) := IdentityChart.metric_eq (origin ha) hg ho hf hsp hV
    (G := G) (fun _ => rfl)
  obtain ⟨W,Φ,hi,hy,hf',hw,hx⟩ := terminal_matching hs hz htop ha hv rfl
    (IdentityChart.source (origin ha)) hf hV hat he h₁ h₂
  have hm' : ∀ y ∈ R.V, ‖R.G y‖ ≤ 8 :=
    fun y hy => (congrArg norm (heq (hv.le hy))).trans_le (hm y (hv.le hy))
  have hn' : ∀ y ∈ R.V, ‖(R.G y).inverse‖ ≤ 8 := by
    intro y hy
    rw [heq (hv.le hy)]
    exact hn y (hv.le hy)
  have hd' : ∀ y ∈ R.V, entryLength (fderiv ℝ R.G y) ≤ B := by
    intro y hy
    rw [(heq.eventuallyEq_of_mem ((cylinder_open a 6).mem_nhds (hv.le hy))).fderiv_eq]
    exact hd y (hv.le hy)
  have hc' : ∀ y ∈ R.V, ‖R.G y - R.G (point 0 (spacePart y))‖ ≤ 1/100 := by
    intro y hy
    have hh := hv.le hy
    have hp : point 0 (spacePart y) ∈ cylinder a 6 :=
      ⟨by simpa using ha,by simpa using hh.2⟩
    rw [heq hh,heq hp]
    exact hc y hh
  have hr' : ∀ y ∈ R.V, y 0 = 0 → ∀ w, R.G y (axis 0) w = -w 0 := by
    intro y hy
    rw [heq (hv.le hy)]
    exact hr y (hv.le hy)
  have hl' : ∀ y ∈ R.V, y 0 = 0 → ∀ w : Target, w 0 = 0 → ‖w‖ ^ 2 / 4 ≤ R.G y w w := by
    intro y hy
    rw [heq (hv.le hy)]
    exact hlow y (hv.le hy)
  have H := graphs_of_matching hs hz htop ha hε hA hB ht hl hb hv hm' hn' hd' hc' hr' hl'
    hat he h₁ h₂ hi hy hf' hw hx
  rw [hv] at H
  exact H.congr heq

end Curvature.Registration.SmallGraph
