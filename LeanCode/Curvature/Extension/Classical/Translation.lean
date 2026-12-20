import Curvature.Extension.Classical.Translation.Raw
import Curvature.Extension.Classical.Sign
import Curvature.Extension.Radial.RightInverse.Exterior

/-!
# Simultaneous translation of the three coupled maps

Lemma 42.5, `st:classical-extension:map`. Both arguments are required
to lie in the prescribed ball. No isometry claim is made for translations
of the weighted norm.
-/

open Filter MeasureTheory Metric Set

noncomputable section

namespace Curvature.Extension.Classical

open Weighted

theorem translateSpace_add {s : ℕ} {ι : Type} [Fintype ι] {L : Layout s ι} {ν : ℝ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (a : X) (u v : Space L E ν) :
    translateSpace a (u + v) = translateSpace a u + translateSpace a v := by
  apply Space.ext
  apply Residual.on_top
  refine ((translateSpace_repr a _).trans
    (translate_ae a (Residual.on_volume (Space.repr_add u v)))).trans ?_
  exact ((Residual.on_volume (Space.repr_add (translateSpace a u) (translateSpace a v))).trans
    ((translateSpace_repr a u).add (translateSpace_repr a v))).symm

theorem RepresentsY.translated {y : Y} {f : X → SourceValue} (hy : RepresentsY y f) (a : X) :
    RepresentsY (Radial.translateY a y) (translate a f) :=
  ⟨(Radial.translateY_fst a y).trans (translate_ae a hy.1),
    (Radial.translateY_snd a y).trans (translate_ae a hy.2)⟩

namespace Residual

attribute [local instance] inputSpace correctionReal pairReal sourceReal
set_option synthInstance.maxHeartbeats 150000

variable {a : X} {y : Input}

theorem L0_translate (a : X) (z : Correction) :
    L0 (translateCorrection a z) = Radial.translateY a (L0 z) :=
  (L0_repr _).unique (((L0_repr z).translated a).congr (L0Raw_translate a z).symm)

theorem h_translate (a : X) (y : Input) : h (translateInput a y) = translateSpace a (h y) := by
  rw [h_apply, h_apply]
  exact (translateSpace_add a y.snd.fst y.fst.val.fst).symm

theorem k_translate (hy : y ∈ ball (0 : Input) τ)
    (hy' : translateInput a y ∈ ball (0 : Input) τ) :
    k (translateInput a y) = translateSpace a (k y) := by
  have he := (k_matrix hy').trans ((translated_joinedK a y.fst y.snd).trans
    (translate_ae a (k_matrix hy).symm))
  apply Space.ext
  apply on_top
  refine EventuallyEq.trans ?_ (translateSpace_repr a (k y)).symm
  filter_upwards [he] with x hx
  exact Subtype.ext (entries.injective hx)

theorem pair_translate {s t : A Sym} {u v : T Sym} (he : s = translateSpace a t)
    (hn : u = translateSpace a v) :
    WithLp.toLp 2 (s,u) = translateP a (WithLp.toLp 2 (t,v)) := by
  subst s u
  rfl

theorem J_translate (hy : y ∈ ball (0 : Input) τ)
    (hy' : translateInput a y ∈ ball (0 : Input) τ) :
    J (translateInput a y) = translateP a (J y) :=
  pair_translate (h_translate a y) (k_translate hy hy')

theorem Phi_translate (hy : y ∈ ball (0 : Input) τ)
    (hy' : translateInput a y ∈ ball (0 : Input) τ) :
    Phi (translateInput a y) = Radial.translateY a (Phi y) :=
  (represents_Phi hy').unique (((represents_Phi hy).translated a).congr
    (PhiRaw_translate a y.fst y.snd (weak_data hy)).symm)

theorem F_translate (hy : y ∈ ball (0 : Input) τ)
    (hy' : translateInput a y ∈ ball (0 : Input) τ) :
    F (translateInput a y) = Radial.translateY a (F y) :=
  (represents_F hy').unique (((represents_F hy).translated a).congr
    (FRaw_translate a y.fst y.snd (weak_data hy)).symm)

end Residual

end Curvature.Extension.Classical
