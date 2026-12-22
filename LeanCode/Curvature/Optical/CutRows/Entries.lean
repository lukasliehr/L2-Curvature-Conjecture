import Curvature.Optical.CutRows.Model

/-!
# Differentiating the restricted scalar entries

Keep the two coordinate vector fields constant in the adapted chart.
Their ambient representatives are constant tangent vectors along this
cut. The intrinsic correction in each slot is the projected connection,
so the ambient tensor in the scalar test need only represent the
restricted values.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.CutRows

open Chart CutAmbient CutLevel
open Tensor (oneFormEquiv)

variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [AddCommGroup V] [Module ℝ V]

local notation "P" => 𝓘(ℝ,Plane)
attribute [local instance] CutLevel.finite

variable {C : CutLevel E M} {t v : ℝ} {Q : Box E} {A : C.ChartAt}
    {p : C.level v} {s : Screen V} {L : C.Lift p s} (R : C.Realization t A Q L)

def conn (x y : C.tangent p) := C.connection (R.fixed x) (R.fixed y) p

theorem conn_symm (x y : C.tangent p) : conn R x y = conn R y x := fixed_symmetric R x y

theorem derivative_entry {r : ℕ} {H : C.CovField v r} {G : (ℝ × E) → (ℝ × E) [×r]→L[ℝ] ℝ}
    (hG : ContDiffOn ℝ ∞ G Q.W) (he : C.TensorExtends t A p H G)
    (x : C.tangent p) (w : Fin r → C.tangent p) :
    fderiv ℝ (fun z => G z (R.push ∘ w)) (atCut t A p) (R.push x) =
      value (C.covariant H p x) w +
        ∑ i, value (H p) (Function.update w i (conn R x (w i))) := by
  letI := (C.embedded v).charted
  letI := (C.embedded v).manifold
  obtain ⟨W,hw,hp,hs,hH⟩ := R.regular_local Q.isOpen (mem_box R) hG he
  let Y : Fin r → Curvature.TangentField Plane (C.level v) := fun i => R.fixed (w i)
  have hY (i) : SmoothOn (Y i) W := ContMDiffOn.mono (R.fixed_smooth (w i)) hs
  have ht := covAlong_value (C.riemannian v).toSmoothMetric hw hp
    (F := H) (b := CutLevel.basis) hH (R.fixed x) hY
  have hu : (fun i => Y i p) = w := funext fun i => R.fixed_value (w i)
  rw [hu,Tensor.covAlong,R.fixed_value] at ht
  have hd := (hG.contDiffAt (Q.isOpen.mem_nhds (mem_box R))).differentiableAt (by simp)
  have hs' := R.scalar_test hd he x w
  rw [hs'] at ht
  rw [(hd.hasFDerivAt.continuousMultilinear_apply_const (R.push ∘ w)).fderiv]
  exact (eq_sub_iff_add_eq.mp ht).symm

theorem derivative_one {H : C.CovField v 1} {G : (ℝ × E) → Lin (ℝ × E) ℝ}
    (hG : ContDiffOn ℝ ∞ G Q.W) (he : C.TensorExtends t A p H (one G))
    (x y : C.tangent p) :
    fderiv ℝ (fun z => G z (R.push y)) (atCut t A p) (R.push x) =
      oneFormEquiv _ (C.covariant H p x) y + oneFormEquiv _ (H p) (conn R x y) := by
  have h := derivative_entry R (one_smooth hG) he x (fun _ => y)
  rw [Fin.sum_univ_one,value_one,value_one,Function.update_self] at h
  exact h

theorem derivative_two {H : C.CovField v 2} {G : (ℝ × E) → Form (ℝ × E)}
    (hG : ContDiffOn ℝ ∞ G Q.W) (he : C.TensorExtends t A p H (two G))
    (x y w : C.tangent p) :
    fderiv ℝ (fun z => G z (R.push y) (R.push w)) (atCut t A p) (R.push x) =
      bilinear (C.covariant H p x) y w +
      (bilinear (H p) (conn R x y) w + bilinear (H p) y (conn R x w)) := by
  have h := derivative_entry R (two_smooth hG) he x ![y,w]
  rw [Fin.sum_univ_two,value_two,value_two,value_two] at h
  simp only [Function.update_self,Function.update_of_ne (show (0:Fin 2) ≠ 1 by decide),
    Function.update_of_ne (show (1:Fin 2) ≠ 0 by decide)] at h
  exact h

/-- A scalar identity along the cut determines every tangential derivative,
even if it does not hold on nearby level sets. -/
theorem derivative_eq {F G : (ℝ × E) → ℝ}
    (hf : DifferentiableAt ℝ F (atCut t A p)) (hg : DifferentiableAt ℝ G (atCut t A p))
    (he : ∀ y, C.insert t v y ∈ Q.W → F (C.insert t v y) = G (C.insert t v y))
    (x : C.tangent p) :
    fderiv ℝ F (atCut t A p) (R.push x) = fderiv ℝ G (atCut t A p) (R.push x) := by
  have h : F ∘ C.insert t v =ᶠ[𝓝 (C.cutChart v A p p)] G ∘ C.insert t v := by
    filter_upwards [(C.insert_smooth t v).continuous.continuousAt.preimage_mem_nhds
      (Q.isOpen.mem_nhds R.center_mem)] with y hy using he y hy
  have hm : C.insert t v (C.cutChart v A p p) = atCut t A p := R.center
  have hf' : DifferentiableAt ℝ F (C.insert t v (C.cutChart v A p p)) := hm.symm ▸ hf
  have hg' : DifferentiableAt ℝ G (C.insert t v (C.cutChart v A p p)) := hm.symm ▸ hg
  have ht := h.fderiv_eq (𝕜 := ℝ)
  rw [(hf'.hasFDerivAt.comp _ (C.has_insert t v _)).fderiv,
    (hg'.hasFDerivAt.comp _ (C.has_insert t v _)).fderiv,hm] at ht
  rw [← show C.vertical (R.frame x) = R.push x from R.vertical_eq x]
  exact DFunLike.congr_fun ht _

end Curvature.Optical.CutRows
