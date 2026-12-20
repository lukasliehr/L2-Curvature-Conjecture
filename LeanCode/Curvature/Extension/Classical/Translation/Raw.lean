import Curvature.Extension.Classical.Translation.Weak
import Curvature.Extension.Classical.Agreement.Congruence

/-!
# Translation of the raw constraints

Each first and second partial is compared as a Lebesgue class before
performing the pointwise contractions.
-/

open Filter MeasureTheory Set

noncomputable section

namespace Curvature.Extension.Classical

open Weighted

variable (h : X) (z : Correction) (b : P)

theorem translated_metric : metric (translateCorrection h z) (translateP h b) =
    translate h (metric z b) := by
  funext x
  simp only [metric, matrixField, metricField, translateCorrection_val, translateP_fst,
    translateSpace_representative, translate]

theorem translated_joinedK :
    joinedK (translateCorrection h z) (translateP h b) =ᵐ[volume] translate h (joinedK z b) := by
  filter_upwards [translateSpace_repr h b.snd, translateSpace_repr h z.val.snd] with x hx hy
  simp only [joinedK, translated_metric, matrixField, translateCorrection_val, translateP_snd,
    hx, hy, translate]

theorem translated_entry {s : ℕ} {ι : Type} [Fintype ι] {L : Layout s ι} {ν : ℝ}
    (u : Space L Sym ν) (i j : Spatial) {α : Weighted.Index} (ha : degree α ≤ s) :
    derivative ⊤ α (fun x => matrixField (translateSpace h u).repr x i j) =ᵐ[volume]
      translate h (derivative ⊤ α (fun x => matrixField u.repr x i j)) := by
  have hw := (u.mem.map (entry i j)).1.partial ha
  have ht := translated_weak h hw
  exact Residual.on_volume (derivative_unique (ht.congr
    (Residual.on_top ((translateSpace_repr h u).fun_comp (entry i j)).symm) EventuallyEq.rfl))

theorem L0Raw_translate :
    L0Raw (translateCorrection h z) =ᵐ[volume] translate h (L0Raw z) := by
  have h₁ (i j : Spatial) := translated_entry h z.val.snd i j
    (α := Weighted.multiplicity ![i]) (by rw [degree_multiplicity])
  have h₂ (i j : Spatial) := translated_entry h z.val.fst i j
    (α := Weighted.multiplicity ![i,j]) (by rw [degree_multiplicity])
  have h₃ (i j : Spatial) := translated_entry h z.val.fst j j
    (α := Weighted.multiplicity ![i,i]) (by rw [degree_multiplicity])
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (h₁ i),
    ae_all_iff.mpr fun i => ae_all_iff.mpr (h₂ i),
    ae_all_iff.mpr fun i => ae_all_iff.mpr (h₃ i)] with x ha hb hc
  simp only [L0Raw, Radial.L, Radial.D, translateCorrection_val, translateP_fst,
    translateP_snd, ha, hb, hc, translate]

theorem PhiRaw_translate (hd : WeakConstraintData z b) :
    PhiRaw (translateCorrection h z) (translateP h b) =ᵐ[volume] translate h (PhiRaw z b) := by
  let z' := translateCorrection h z
  let b' := translateP h b
  have hg (x : X) : metric z' b' x = metric z b (x + h) :=
    congrFun (translated_metric h z b) x
  have hk := translated_joinedK h z b
  have hΓ : ∀ᵐ x ∂volume, ∀ a i j, christoffel weakD (metric z' b') a i j x =
      christoffel weakD (metric z b) a i j (x + h) := by
    have hm (i j l : Spatial) := weakD_translate h (hd.metric_partial i j l)
      (g := fun x => metric z' b' x j l) (.of_forall fun x => congrArg (fun M : Matrix3 => M j l) (hg x))
    filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      ae_all_iff.mpr (hm i j)] with x hx
    exact christoffel_congr_at (hg x) hx
  have he (a i j : Spatial) : christoffel weakD (metric z' b') a i j =ᵐ[volume]
      translate h (christoffel weakD (metric z b) a i j) := hΓ.mono fun _ hx => hx a i j
  have h₁ (i j l : Spatial) := weakD_translate h (hd.connection_first i j l) (he i j l)
  have h₂ (i j l : Spatial) := weakD_translate h (hd.connection_second i j l) (he i i l)
  have h₃ (i j l : Spatial) := weakD_translate h (hd.second_partial i j l)
    (g := fun x => joinedK z' b' x j l) (hk.fun_comp fun M : Matrix3 => M j l)
  filter_upwards [hk, hΓ,
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr (h₁ i j),
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr (h₂ i j),
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr (h₃ i j)]
      with x hy hz ha hb hc
  exact PhiRaw_congr_at (d := weakD) (k := joinedK z b) (hg x) hy hz ha hb hc

theorem FRaw_translate (hd : WeakConstraintData z b) :
    FRaw (translateCorrection h z) (translateP h b) =ᵐ[volume] translate h (FRaw z b) :=
  (L0Raw_translate h z).sub (PhiRaw_translate h z b hd)

end Curvature.Extension.Classical
