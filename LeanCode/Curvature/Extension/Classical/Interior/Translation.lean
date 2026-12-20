import Curvature.Extension.Classical.Interior.Shift
import Curvature.Extension.Classical.Translation.Basic
import Curvature.Measure.TestConvolution
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Smooth translation into the ordered weighted Hilbert spaces

The maps into the closed graphs are smooth because their individual
L² coordinates are smooth. The order-zero coordinate detects each
parameter derivative of the translated class.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical.Interior

open Weighted Sobolev

theorem smooth_submodule {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Submodule ℝ E} [CompleteSpace S] {f : X → S}
    (h : ContDiffAt ℝ ∞ (fun x => (f x).val) 0) : ContDiffAt ℝ ∞ f 0 := by
  convert! S.orthogonalProjectionOnto.contDiff.contDiffAt.comp (0 : X) h using 1
  funext x
  exact (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _).symm

theorem jet_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X → E} {x : X} (hf : ContDiffAt ℝ ∞ f x)
    (L : E →L[ℝ] F) {m : ℕ} (σ : Fin m → X) :
    jet σ (L ∘ f) x = L (jet σ f x) := by
  rw [jet,L.iteratedFDeriv_comp_left hf (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {s : ℕ} {ν : ℝ} {ι : Type} [Fintype ι] {L : Layout s ι} {f : X → E} {u : Space L E ν}

theorem shift_entry (hf : ContDiff ℝ ∞ f) (hr : u.repr =ᵐ[volume] f) (h : X) (i : ι) :
    ⇑((translateSpace h u).val i) =ᵐ[vol ⊤] fun x =>
      multiplier ν (L.idx i).val x • classicalPartial (L.idx i).val f (x+h) := by
  let a := L.idx i
  have hw : HasWeakPartial ⊤ a.val f (classicalPartial a.val f) :=
    (classical_weak (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl s)).contDiffOn
      a.val (Sobolev.mem_indices.mp a.property)).1
  have h₁ : derivative ⊤ a.val u.repr =ᵐ[volume] classicalPartial a.val f := by
    rw [← Weighted.vol_top]
    exact HasWeakDeriv.eq_of_source (u.mem.1.weak a) hw (ae_restrict_of_ae hr)
  have h₂ : derivative ⊤ a.val (translate h u.repr) =ᵐ[volume]
      translate h (derivative ⊤ a.val u.repr) := by
    simpa only [one_smul, one_pow, translate, add_comm h] using!
      u.mem.1.scaled_derivative 1 h zero_lt_one (Sobolev.mem_indices.mp a.property)
  have h₃ : derivative ⊤ a.val (translateSpace h u).repr =ᵐ[vol ⊤]
      derivative ⊤ a.val (translate h u.repr) :=
    HasWeakDeriv.eq_of_source ((translateSpace h u).mem.1.weak a)
      ((u.mem.translated h).1.weak a) (ae_restrict_of_ae (translateSpace_repr h u))
  refine ((translateSpace h u).entry_ae i).trans ?_
  have h₄ := h₃.trans (ae_restrict_of_ae (h₂.trans (translate_ae h h₁)))
  exact (EventuallyEq.refl _ _).smul h₄

theorem smooth_shift_space (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hr : u.repr =ᵐ[volume] f) :
    ContDiffAt ℝ ∞ (fun h => translateSpace h u) 0 := by
  apply smooth_submodule
  refine (contDiffAt_piLp 2).mpr fun i => ?_
  let vs := coordinateDirections (L.idx i).val
  exact (shift_L2 Weighted.vol_top (directional_contDiff hf vs) (compact_directional hf hk vs)
    (continuous_multiplier ν (L.idx i).val) (fun h => shift_entry hf hr h i)).1

theorem jet_shift_space (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hr : u.repr =ᵐ[volume] f) {m : ℕ} (σ : Fin m → X) :
    (jet σ (fun h => translateSpace h u) 0).repr =ᵐ[volume] jet σ f := by
  obtain ⟨i,hi⟩ := L.covers (zeroIndex s)
  let w := multiplier ν 0
  let P := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => Slot ⊤ E) i).comp (jetRange L E ν).subtypeL
  have hp (v : Space L E ν) : ⇑(P v) =ᵐ[vol ⊤] fun x => w x • v.repr x := by
    have hh := v.entry_ae i
    rw [hi] at hh
    simpa only [term, zeroIndex, derivative_zero] using! hh
  have he (h : X) : ⇑(P (translateSpace h u)) =ᵐ[vol ⊤] fun x => w x • f (x+h) :=
    (hp _).trans ((EventuallyEq.refl _ _).smul
      (ae_restrict_of_ae ((translateSpace_repr h u).trans (translate_ae h hr))))
  let Φ := fun h => translateSpace h u
  have hh := (shift_L2 (Φ := P ∘ Φ) Weighted.vol_top hf hk (continuous_multiplier ν 0) he).2 σ
  rw [jet_comp (smooth_shift_space hf hk hr)] at hh
  rw [← Weighted.vol_top]
  filter_upwards [hh, hp (jet σ Φ 0)] with x hx hx'
  exact smul_right_injective _ (multiplier_pos ν 0 x).ne' (hx'.symm.trans hx)

end Curvature.Extension.Classical.Interior
