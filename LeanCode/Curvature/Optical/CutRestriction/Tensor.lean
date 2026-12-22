import Curvature.Optical.CutRestriction.Regular

/-!
# Restricting arbitrary covariant screen derivatives

For `st:ff098-1:restriction`, all slots are projected, including the
directions in which the test vectors are differentiated. It suffices
that the tensor representative be projected at the point where it is
evaluated. The ambient representative is smooth on an open set and
only its values on the fixed cut are used for tangent differentiations.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.CutLevel.Realization

open Atlas Chart CutAmbient

variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [AddCommGroup V] [Module ℝ V]
    {C : CutLevel E M} {t v : ℝ} {D : Box E} {A : C.ChartAt}
    {p : C.level v} {s : Screen V} {L : C.Lift p s} (R : C.Realization t A D L)
    {r : ℕ} {H : C.CovField v r}

local notation "P" => 𝓘(ℝ,Plane)
local notation "Z" => ℝ × E
attribute [local instance] CutLevel.finite

def fixed (x : C.tangent p) : C.TangentField v :=
  letI := (C.embedded v).charted
  constantField (C.cutChart v A p) (R.frame x)

theorem fixed_smooth (x : C.tangent p) :
    C.Smooth (R.fixed x) (C.cutChart v A p).source := by
  letI := (C.embedded v).charted
  letI := (C.embedded v).manifold
  exact constantField_smooth (C.cutAtlas v A p) (R.frame x)

theorem fixed_components {q : C.level v} (hq : q ∈ (C.cutChart v A p).source)
    (x : C.tangent p) :
    letI := (C.embedded v).charted
    mfderiv P P (C.cutChart v A p) q (R.fixed x q) = R.frame x := by
  letI := (C.embedded v).charted
  have ha := C.cutAtlas v A p
  exact (vectorCoords_apply ha hq (R.fixed x)).symm.trans
    (constantField_coords ha (R.frame x) ((C.cutChart v A p).map_source hq))

theorem fixed_value (x : C.tangent p) : R.fixed x p = x :=
  R.frame.injective (R.fixed_components R.source x)

def push (x : C.tangent p) := R.linear (L.e x).val

theorem π_push (x : C.tangent p) : R.π (R.push x) = R.push x := by
  rw [push,π_linear,s.proj_eq (L.e _).property]

theorem fixed_cov (x y : C.tangent p) :
    R.push (C.connection (R.fixed x) (R.fixed y) p) =
      R.π (christoffel D.g (t,A.chart p.val) (R.push x) (R.push y)) := by
  letI := (C.embedded v).charted
  let φ := C.cutChart v A p
  have hp : p ∈ φ.source := R.source
  have he : C.Extends t A p (R.fixed y) (fun _ => R.push y) := by
    unfold Extends
    filter_upwards [φ.open_target.mem_nhds (φ.map_source hp)] with z hz
    exact (R.vertical_eq y).symm.trans (congrArg C.vertical
      (constantField_coords (C.cutAtlas v A p) (R.frame y) hz).symm)
  have he' := R.projected_connection φ.open_source hp (R.fixed_smooth y)
    (differentiableAt_const (R.push y)) he (R.fixed x)
  dsimp only at he'
  rw [fderiv_const_apply,zero_apply,zero_add,R.fixed_value] at he'
  exact he'.symm

theorem scalar_test {G : (ℝ × E) → (ℝ × E) [×r]→L[ℝ] ℝ}
    (hd : DifferentiableAt ℝ G (t,A.chart p.val)) (he : C.TensorExtends t A p H G)
    (x : C.tangent p) (w : Fin r → C.tangent p) :
    letI := (C.embedded v).charted
    act (R.fixed x) (fun q => value (H q) (fun i => R.fixed (w i) q)) p =
      fderiv ℝ G (t,A.chart p.val) (R.push x) (R.push ∘ w) := by
  letI := (C.embedded v).charted
  let φ := C.cutChart v A p
  have hp : p ∈ φ.source := R.source
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => Z) ℝ (R.push ∘ w)
  let a := ev ∘ G ∘ C.insert t v
  have hd' : DifferentiableAt ℝ G (C.insert t v (φ p)) := by
    rw [R.center]
    exact hd
  have ha := ev.hasFDerivAt.comp (φ p) (hd'.hasFDerivAt.comp _ (C.has_insert t v _))
  have hs : (fun q => value (H q) (fun i => R.fixed (w i) q)) =ᶠ[𝓝 p] a ∘ φ := by
    unfold TensorExtends at he
    filter_upwards [φ.open_source.mem_nhds hp,he] with q hq hq'
    rw [hq' (fun i => R.fixed (w i) q)]
    apply congrArg (G (C.insert t v (φ q)))
    funext i
    rw [R.fixed_components hq,R.vertical_eq]
    rfl
  rw [act_coord (C.cutAtlas v A p) hp hs ha.differentiableAt,ha.fderiv]
  change fderiv ℝ G (C.insert t v (C.cutChart v A p p))
    (C.vertical (R.frame (R.fixed x p))) (R.push ∘ w) = _
  rw [R.fixed_value,R.vertical_eq,R.center]
  rfl

set_option maxHeartbeats 450000 in
/-- The intrinsic covariant derivative equals the ambient derivative on
all lifted tangent slots, including the scalar case r = 0. -/
theorem projected_tensor {G : (ℝ × E) → (ℝ × E) [×r]→L[ℝ] ℝ} {O : Set (ℝ × E)}
    (ho : IsOpen O) (hz : (t,A.chart p.val) ∈ O) (hG : ContDiffOn ℝ ∞ G O)
    (he : C.TensorExtends t A p H G)
    (hπ : ∀ u, G (t,A.chart p.val) (R.π ∘ u) = G (t,A.chart p.val) u)
    (x : C.tangent p) (w : Fin r → C.tangent p) :
    value (C.covariant H p x) w =
      covDeriv (christoffel D.g) G (t,A.chart p.val) (Fin.cons (R.push x) (R.push ∘ w)) := by
  letI := (C.embedded v).charted
  letI := (C.embedded v).manifold
  obtain ⟨W,hw,hp,hs,hH⟩ := R.regular_local ho hz hG he
  let Y : Fin r → Curvature.TangentField Plane (C.level v) := fun i => R.fixed (w i)
  have hY (i) : SmoothOn (Y i) W :=
    ContMDiffOn.mono (R.fixed_smooth (w i)) hs
  have ht := covAlong_value (C.riemannian v).toSmoothMetric hw hp
    (F := H) (b := basis) hH (R.fixed x) hY
  have hu : (fun i => Y i p) = w := funext fun i => R.fixed_value (w i)
  rw [hu,Tensor.covAlong,R.fixed_value] at ht
  have hd := (hG.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
  have hs' := R.scalar_test hd he x w
  refine ht.trans ?_
  rw [hs',covDeriv_apply]
  simp only [Fin.cons_zero,Fin.tail_cons,Fin.cons_succ]
  refine congrArg (_ - ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [R.tensor_value he,← hπ (Function.update (R.push ∘ w) i _)]
  apply congrArg (G _)
  funext j
  by_cases hj : j = i
  · subst j
    simp only [Function.comp_apply,Function.update_self]
    exact R.fixed_cov x (w i)
  simp only [Function.comp_apply,Function.update_of_ne hj,R.π_push]
  rfl

end Curvature.Optical.CutLevel.Realization
