import Curvature.Extension.Classical.Interior.Translation
import Curvature.Extension.Classical.Residual.Inverse

/-! # Linear operations and translations of local smooth extensions -/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical.Interior

open Weighted
attribute [local instance] Residual.correctionReal Residual.pairReal Residual.sourceReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 650000

variable {z z' : Correction} {v u : X → CorrectionValue}
    {S : Set X} {B C : ℝ}

theorem Represents.add (h : Represents z v) (h' : Represents z' u) :
    Represents (z+z') (v+u) := by
  constructor
  · have hh := Space.repr_add z.val.fst z'.val.fst
    have hh := Residual.on_volume hh
    exact hh.trans (h.1.add h'.1)
  · have hh := Space.repr_add z.val.snd z'.val.snd
    have hh := Residual.on_volume hh
    exact hh.trans (h.2.add h'.2)

theorem Represents.smul (h : Represents z v) (a : ℝ) :
    Represents (a • z) (a • v) := by
  constructor
  · have hh := Space.repr_smul a z.val.fst
    have hh := Residual.on_volume hh
    exact hh.trans (h.1.const_smul a)
  · have hh := Space.repr_smul a z.val.snd
    have hh := Residual.on_volume hh
    exact hh.trans (h.2.const_smul a)

theorem Extends.add (h : Extends S v B) (h' : Extends S u C) :
    Extends S (v + u) (B + C) := by
  obtain ⟨z,hz,w,hw,hk,hr,he⟩ := h
  obtain ⟨z',hz',w',hw',hk',hr',he'⟩ := h'
  exact ⟨z+z',(norm_add_le _ _).trans (add_le_add hz hz'),w+w',hw.add hw',hk.add hk',
    hr.add hr',he.add he'⟩

theorem Extends.smul (h : Extends S v B) (a : ℝ) :
    Extends S (a • v) (‖a‖ * B) := by
  obtain ⟨z,hz,w,hw,hk,hr,he⟩ := h
  refine ⟨a • z, ?_, a • w, contDiff_const.smul hw, ?_, hr.smul a, he.const_smul a⟩
  · refine (norm_smul_le a z).trans ?_
    exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
  · exact hk.comp_left (g := fun w => a • w) (smul_zero a)

theorem Represents.translated (h : Represents z v) (a : X) :
    Represents (translateCorrection a z) (translate a v) :=
  ⟨(translateSpace_repr a z.val.fst).trans (translate_ae a h.1),
    (translateSpace_repr a z.val.snd).trans (translate_ae a h.2)⟩

theorem Represents.unique (h : Represents z v) (h' : Represents z' v) : z = z' := by
  apply Subtype.ext
  exact (WithLp.equiv 2 (A Sym × T Sym)).injective
    (Prod.ext (Space.ext (ae_restrict_of_ae (h.1.trans h'.1.symm)))
      (Space.ext (ae_restrict_of_ae (h.2.trans h'.2.symm))))

theorem Represents.shift_zero (h : Represents z v) : translateCorrection 0 z = z := by
  apply Represents.unique _ h
  simpa only [show translate 0 v = v by funext x; simp [translate]] using h.translated 0

def firstL : CorrectionValue →L[ℝ] Sym := WithLp.fstL 2 ℝ Sym Sym0

def secondL : CorrectionValue →L[ℝ] Sym :=
  includeSym0.comp (WithLp.sndL 2 ℝ Sym Sym0)

theorem smooth_pair {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] {f : X → E} {g : X → F}
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    ContDiffAt ℝ ∞ (fun x => WithLp.toLp 2 (f x,g x)) 0 :=
  WithLp.contDiff_toLp.contDiffAt.comp (0:X) (hf.prodMk hg)

private abbrev normedSpaceA : NormedSpace ℝ (A Sym) := inferInstance
private abbrev normedSpaceT : NormedSpace ℝ (T Sym) := inferInstance
attribute [local instance] normedSpaceA normedSpaceT

theorem smooth_shift_correction (hv : ContDiff ℝ ∞ v) (hk : HasCompactSupport v)
    (hr : Represents z v) :
    ContDiffAt ℝ ∞ (fun h => translateCorrection h z) 0 := by
  have ha := smooth_shift_space (firstL.contDiff.comp hv)
    (hk.comp_left (map_zero firstL)) hr.1
  have hb := smooth_shift_space (secondL.contDiff.comp hv)
    (hk.comp_left (map_zero secondL)) hr.2
  refine smooth_submodule (E := P) (S := correctionSpace) (f := fun h => translateCorrection h z) ?_
  exact smooth_pair (E := A Sym) (F := T Sym) ha hb

theorem jet_shift_correction (hv : ContDiff ℝ ∞ v) (hk : HasCompactSupport v)
    (hr : Represents z v) {m : ℕ} (σ : Fin m → X) :
    Represents (jet σ (fun h => translateCorrection h z) 0) (jet σ v) := by
  have hd := smooth_shift_correction hv hk hr
  let L₁ : Correction →L[ℝ] A Sym :=
    (WithLp.fstL 2 ℝ (A Sym) (T Sym)).comp correctionSpace.subtypeL
  let L₂ : Correction →L[ℝ] T Sym :=
    (WithLp.sndL 2 ℝ (A Sym) (T Sym)).comp correctionSpace.subtypeL
  constructor
  · change (L₁ (jet σ _ 0)).repr =ᵐ[volume] _
    rw [← jet_comp (F := A Sym) hd L₁ σ]
    refine (jet_shift_space (firstL.contDiff.comp hv) (hk.comp_left (map_zero firstL)) hr.1 σ).trans ?_
    exact .of_forall fun _ => jet_comp hv.contDiffAt firstL σ
  · change (L₂ (jet σ _ 0)).repr =ᵐ[volume] _
    rw [← jet_comp (F := T Sym) hd L₂ σ]
    refine (jet_shift_space (secondL.contDiff.comp hv) (hk.comp_left (map_zero secondL)) hr.2 σ).trans ?_
    exact .of_forall fun _ => jet_comp hv.contDiffAt secondL σ

end Curvature.Extension.Classical.Interior
