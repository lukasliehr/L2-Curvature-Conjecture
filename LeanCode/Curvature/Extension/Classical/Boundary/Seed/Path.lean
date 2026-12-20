import Curvature.Extension.Classical.Interior.Representatives

/-!
# Smooth translation of the free seed

The two representatives have compact support and are globally smooth.
Translation by a base point followed by translation near zero gives
smoothness of the entire path in the ordered Hilbert product norm.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical.Boundary

open Interior Weighted

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {s : ℕ} {ν : ℝ} {ι : Type} [Fintype ι] {L : Layout s ι} {f : X → E}
    {u : Space L E ν}

theorem shift_zero (u : Space L E ν) : translateSpace 0 u = u :=
  Space.ext (Residual.on_top ((translateSpace_repr 0 u).trans
    (.of_forall fun x => by rw [translate, add_zero])))

theorem shift_shift (a b : X) (u : Space L E ν) :
    translateSpace a (translateSpace b u) = translateSpace (a+b) u := by
  apply Space.ext
  apply Residual.on_top
  refine (translateSpace_repr _ _).trans ((translate_ae _ (translateSpace_repr _ _)).trans ?_)
  refine EventuallyEq.trans ?_ (translateSpace_repr _ _).symm
  exact .of_forall fun x => by simp only [translate, add_assoc]

theorem smooth_shift_global (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hr : u.repr =ᵐ[volume] f) : ContDiff ℝ ∞ (fun a => translateSpace a u) := by
  refine contDiff_iff_contDiffAt.mpr fun a => ?_
  have h₁ : ContDiff ℝ ∞ (translate a f) := hf.comp (contDiff_id.add contDiff_const)
  have h₂ : HasCompactSupport (translate a f) := hk.comp_homeomorph (Homeomorph.addRight a)
  have h₃ := (translateSpace_repr a u).trans (translate_ae a hr)
  have hs := smooth_shift_space h₁ h₂ h₃
  have he : (fun b => translateSpace b u) =
      (fun z => translateSpace z (translateSpace a u)) ∘ (fun b => b - a) := by
    funext b
    rw [Function.comp_apply, shift_shift, sub_add_cancel]
  rw [he]
  apply ContDiffAt.comp a _ (contDiffAt_id.sub contDiffAt_const)
  simpa only [id_eq, sub_self] using hs

end

private theorem smooth_pair_global {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] {f : X → E} {g : X → F}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => WithLp.toLp 2 (f x,g x)) :=
  WithLp.contDiff_toLp.comp (hf.prodMk hg)

private abbrev normedSpaceA : NormedSpace ℝ (A Sym) := inferInstance
private abbrev normedSpaceT : NormedSpace ℝ (T Sym) := inferInstance
attribute [local instance] Residual.pairReal normedSpaceA normedSpaceT
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 600000

def seedPath (c : Choices) (d : Data) (a : X) := translateP a (d.seedClass c)

theorem seedPath_zero (c : Choices) (d : Data) :
    seedPath c d 0 = d.seedClass c := by
  unfold seedPath translateP
  rw [shift_zero, shift_zero]
  rfl

theorem q_compact (c : Choices) (d : Data) : HasCompactSupport (d.qFree c) :=
  Ball.compact_extend c.width_range.1 d.perturbation

theorem k_compact (c : Choices) (d : Data) : HasCompactSupport (d.kFree c) :=
  Ball.compact_extend c.width_range.1 d.k

theorem seedPath_smooth (c : Choices) (d : Data) :
    ContDiff ℝ ∞ (seedPath c d) := by
  have h₁ := smooth_shift_global (d.qFree_smooth c) (q_compact c d) (d.seedClass_fst_ae c)
  have h₂ := smooth_shift_global (d.kFree_smooth c) (k_compact c d) (d.seedClass_snd_ae c)
  exact smooth_pair_global (E := A Sym) (F := T Sym) h₁ h₂

theorem seedPath_jets (c : Choices) (d : Data) {j : ℕ} (σ : Fin j → X) :
    (Interior.jet σ (seedPath c d) 0).fst.repr =ᵐ[volume] Interior.jet σ (d.qFree c) ∧
    (Interior.jet σ (seedPath c d) 0).snd.repr =ᵐ[volume] Interior.jet σ (d.kFree c) := by
  let L₁ : P →L[ℝ] A Sym := WithLp.fstL 2 ℝ (A Sym) (T Sym)
  let L₂ : P →L[ℝ] T Sym := WithLp.sndL 2 ℝ (A Sym) (T Sym)
  have hs := (seedPath_smooth c d).contDiffAt (x := 0)
  constructor
  · change (L₁ (Interior.jet σ _ 0)).repr =ᵐ[volume] _
    rw [← jet_comp (F := A Sym) hs L₁ σ]
    exact jet_shift_space (d.qFree_smooth c) (q_compact c d) (d.seedClass_fst_ae c) σ
  · change (L₂ (Interior.jet σ _ 0)).repr =ᵐ[volume] _
    rw [← jet_comp (F := T Sym) hs L₂ σ]
    exact jet_shift_space (d.kFree_smooth c) (k_compact c d) (d.seedClass_snd_ae c) σ

end Curvature.Extension.Classical.Boundary
