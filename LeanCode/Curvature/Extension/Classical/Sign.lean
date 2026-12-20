import Curvature.Extension.Classical.Sign.Raw
import Curvature.Extension.Classical.Residual.Formula

/-!
# Sign symmetry of the three coupled maps

Lemma 42.5, `st:classical-extension:map`. Sign reversal preserves the
whole input ball, and the residual identities hold as Sobolev classes.
-/

open Filter MeasureTheory Metric Set

noncomputable section

namespace Curvature.Extension.Classical

open Weighted

theorem signY_sub (u v : Y) : signY (u - v) = signY u - signY v := by
  apply (WithLp.equiv 2 (Z ℝ × Z X)).injective
  apply Prod.ext
  · rfl
  · change -(u.snd - v.snd) = -u.snd - -v.snd
    abel

theorem RepresentsY.sign {y : Y} {f : X → SourceValue} (hy : RepresentsY y f) :
    RepresentsY (signY y) (fun x => reversePair (f x)) := by
  refine ⟨hy.1, ?_⟩
  exact (Residual.on_volume (Space.repr_neg y.snd)).trans hy.2.neg

theorem RepresentsY.congr {y : Y} {f g : X → SourceValue} (hy : RepresentsY y f)
    (he : f =ᵐ[volume] g) : RepresentsY y g :=
  ⟨hy.1.trans (he.fun_comp WithLp.fst), hy.2.trans (he.fun_comp WithLp.snd)⟩

namespace Residual

attribute [local instance] inputSpace correctionReal pairReal sourceReal
set_option synthInstance.maxHeartbeats 150000

variable {y : Input}

@[simp] theorem signInput_mem {r : ℝ} : signInput y ∈ ball (0 : Input) r ↔ y ∈ ball (0 : Input) r :=
  by
    rw [mem_ball, mem_ball, dist_zero_right, dist_zero_right]
    exact iff_of_eq (congrArg (· < r) (norm_signInput y))

theorem L0_sign (z : Correction) : L0 (signCorrection z) = signY (L0 z) := by
  rw [L0_apply, L0_apply]
  change WithLp.toLp 2 (scalarLinear z.val.fst, momentumLinear (-z.val.snd)) = _
  rw [map_neg]
  rfl

theorem t_neg_eq {u v : T Sym}
    (he : matrixField u.repr =ᵐ[volume] -matrixField v.repr) : u = -v := by
  apply Space.ext
  apply on_top
  filter_upwards [he, on_volume (Space.repr_neg v)] with x hx hh
  rw [hh]
  apply Subtype.ext
  apply entries.injective
  change matrixField u.repr x = entries (-(v.repr x).val)
  rw [map_neg]
  exact hx

theorem k_sign (hy : y ∈ ball (0 : Input) τ) : k (signInput y) = -k y :=
  t_neg_eq ((k_matrix (signInput_mem.mpr hy)).trans
    ((joinedK_sign y.fst y.snd).trans (k_matrix hy).symm.neg))

theorem h_sign (y : Input) : h (signInput y) = h y :=
  (h_apply (signInput y)).trans (h_apply y).symm

theorem pair_sign {s t : A Sym} {u v : T Sym} (he : s = t) (hn : u = -v) :
    WithLp.toLp 2 (s,u) = signP (WithLp.toLp 2 (t,v)) := by
  subst s u
  rfl

theorem J_sign (hy : y ∈ ball (0 : Input) τ) : J (signInput y) = signP (J y) :=
  pair_sign (h_sign y) (k_sign hy)

theorem Phi_sign (hy : y ∈ ball (0 : Input) τ) : Phi (signInput y) = signY (Phi y) :=
  (represents_Phi (signInput_mem.mpr hy)).unique
    ((represents_Phi hy).sign.congr (PhiRaw_sign (weak_data hy)).symm)

theorem F_sign (hy : y ∈ ball (0 : Input) τ) : F (signInput y) = signY (F y) := by
  exact (congrArg₂ (· - ·) (L0_sign y.fst) (Phi_sign hy)).trans (signY_sub _ _).symm

end Residual

end Curvature.Extension.Classical
