import Curvature.Optical.CutRestriction.Vector

/-!
# Smoothness of restricted covariant tensors

Use arbitrary smooth tangent tests on the cut. In the adapted chart
their lifts are smooth functions of the two free variables. For rank
zero this reduces to ordinary composition with the affine insertion.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.CutLevel

open Atlas Chart CutAmbient

private theorem smooth_evaluation {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {x : X} {r : ℕ}
    {G : X → Y [×r]→L[ℝ] ℝ} {a : Fin r → X → Y}
    (hG : ContDiffAt ℝ ∞ G x) (ha : ∀ i, ContDiffAt ℝ ∞ (a i) x) :
    ContDiffAt ℝ ∞ (fun z => G z (fun i => a i z)) x := by
  induction r with
  | zero =>
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Y) ℝ Fin.elim0
    refine (L.contDiff.contDiffAt.comp x hG).congr_of_eventuallyEq
      (Eventually.of_forall fun z => ?_)
    exact congrArg (G z) (Subsingleton.elim _ _)
  | succ r ih =>
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (r+1) => Y) ℝ
    have H := (L.contDiff.contDiffAt.comp x hG).clm_apply (ha 0)
    refine (ih (a := fun i => a i.succ) H (fun i => ha i.succ)).congr_of_eventuallyEq
      (Eventually.of_forall fun z => ?_)
    exact congrArg (G z) (Fin.cons_self_tail (fun i => a i z)).symm

variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [AddCommGroup V] [Module ℝ V]

local notation "P" => 𝓘(ℝ,Plane)
local notation "Z" => ℝ × E
attribute [local instance] finite

def TensorExtends (C : CutLevel E M) (t : ℝ) (A : C.ChartAt) {v : ℝ} (p : C.level v)
    {r : ℕ} (H : C.CovField v r) (G : Z → Z [×r]→L[ℝ] ℝ) : Prop :=
  letI := (C.embedded v).charted
  let φ := C.cutChart v A p
  ∀ᶠ q in 𝓝 p, ∀ w : Fin r → C.tangent q,
    value (H q) w = G (C.insert t v (φ q)) (fun i => C.vertical (mfderiv P P φ q (w i)))

abbrev basis := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

def Regular (C : CutLevel E M) {v : ℝ} {r : ℕ} (H : C.CovField v r)
    (W : Set (C.level v)) : Prop :=
  letI := (C.embedded v).charted
  Tensor.RegularOn basis ∞ H W

namespace Realization

variable {C : CutLevel E M} {t v : ℝ} {D : Box E} {A : C.ChartAt}
    {p : C.level v} {s : Screen V} {L : C.Lift p s} (R : C.Realization t A D L)
    {r : ℕ} {H : C.CovField v r}

include R in
theorem regular_local {G : (ℝ × E) → (ℝ × E) [×r]→L[ℝ] ℝ} {O : Set (ℝ × E)}
    (ho : IsOpen O) (hz : (t,A.chart p.val) ∈ O) (hG : ContDiffOn ℝ ∞ G O)
    (he : C.TensorExtends t A p H G) :
    ∃ W : Set (C.level v), IsOpen W ∧ p ∈ W ∧ W ⊆ (C.cutChart v A p).source ∧ C.Regular H W := by
  letI := (C.embedded v).charted
  letI := (C.embedded v).manifold
  let φ := C.cutChart v A p
  have ha := C.cutAtlas v A p
  have hp : p ∈ φ.source := R.source
  have hm : C.insert t v (φ p) ∈ O := by rw [R.center]; exact hz
  have hh : ∀ᶠ q in 𝓝 p, C.insert t v (φ q) ∈ O :=
    ((C.insert_smooth t v).continuous.continuousAt.comp (x := p)
      (φ.continuousAt hp)).preimage_mem_nhds (ho.mem_nhds hm)
  unfold TensorExtends at he
  obtain ⟨W,hw,hw',hp'⟩ := mem_nhds_iff.mp ((φ.open_source.eventually_mem hp).and (hh.and he))
  refine ⟨W,hw',hp',fun _ h => (hw h).1,regular_of_values basis hw' ?_⟩
  intro U hu hU X hX q hq
  have hq' := (hw (hU hq)).1
  have h₀ := (hG.contDiffAt (ho.mem_nhds (hw (hU hq)).2.1)).comp (φ q)
    (C.insert_smooth t v).contDiffAt
  have h₁ (i) : ContDiffAt ℝ ∞ (fun y => C.vertical (vectorCoords φ (X i) y)) (φ q) :=
    C.vertical.contDiff.contDiffAt.comp _ ((vectorCoords_regularAt_iff ha hq'
      (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).mpr ((hX i).contMDiffAt (hu.mem_nhds hq)))
  have h₂ := smooth_evaluation h₀ h₁
  apply ContMDiffAt.contMDiffWithinAt
  apply (h₂.contMDiffAt.comp q (contMDiffAt_of_mem_maximalAtlas ha hq')).congr_of_eventuallyEq
  filter_upwards [hu.mem_nhds hq] with u hu'
  have hu₀ := (hw (hU hu')).1
  rw [(hw (hU hu')).2.2 (fun i => X i u)]
  simp only [Function.comp_apply,φ,vectorCoords_apply ha hu₀]
  rfl

theorem tensor_value {G : (ℝ × E) → (ℝ × E) [×r]→L[ℝ] ℝ}
    (he : C.TensorExtends t A p H G) (w : Fin r → C.tangent p) :
    value (H p) w = G (t,A.chart p.val) (fun i => R.linear (L.e (w i)).val) := by
  letI := (C.embedded v).charted
  have h := Filter.Eventually.self_of_nhds he w
  rw [R.center] at h
  refine h.trans (congrArg (G _) ?_)
  funext i
  exact R.vertical_eq (w i)

end Realization
end Curvature.Optical.CutLevel
