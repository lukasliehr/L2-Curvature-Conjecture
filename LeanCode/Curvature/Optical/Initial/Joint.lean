import Curvature.Optical.Initial.Derivatives
import Curvature.Optical.Background.Partials

/-!
# Joint regularity on the open time strip

Step 4 of Lemma 29.13 (`st:fd031-1:initial-derivatives`). The induction
keeps the derivatives in their multilinear spaces. At a fixed total order,
we start from the purely spatial jet and descend in the number of spatial
slots. Each step uses the time derivative of that jet and the next spatial
jet as the two partial differentials.
-/

open Filter Set Function
open scoped ContDiff Topology
open Curvature.Parabolic

noncomputable section

namespace Curvature.Optical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Jointly $C^m$ partial differentials give $C^{m+1}$ regularity. -/
theorem partials_succ {O : Set (ℝ × E)} (ho : IsOpen O) {m : ℕ}
    {f A : ℝ × E → F} {B : ℝ × E → E →L[ℝ] F}
    (ha : ContDiffOn ℝ m A O) (hb : ContDiffOn ℝ m B O)
    (h₁ : ∀ p ∈ O, HasDerivAt (fun t => f (t, p.2)) (A p) p.1)
    (h₂ : ∀ p ∈ O, HasFDerivAt (fun x => f (p.1, x)) (B p) p.2) :
    ContDiffOn ℝ (m + 1 : ℕ) f O := by
  let L := ContinuousLinearMap.smulRightL ℝ ℝ F (ContinuousLinearMap.id ℝ ℝ)
  have hc : ContDiffOn ℝ m (fun p => ContinuousLinearMap.toSpanSingleton ℝ (A p)) O :=
    L.contDiff.comp_contDiffOn ha
  have hd := (continuous_partials (f := f) ho hc.continuousOn hb.continuousOn
    (fun p hp => (h₁ p hp).hasFDerivAt) h₂).2
  rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen ho]
  refine ⟨fun p hp => (hd p hp).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  have H := (hc.clm_comp (contDiffOn_const (c := ContinuousLinearMap.fst ℝ ℝ E))).add
    (hb.clm_comp (contDiffOn_const (c := ContinuousLinearMap.snd ℝ ℝ E)))
  exact H.congr fun p hp => (hd p hp).fderiv.trans
    (ContinuousLinearMap.comp_fst_add_comp_snd _ _).symm

/-- Each spatial derivative consumes one order of joint regularity. -/
theorem spatialJet_joint {O : Set (ℝ × E)} (ho : IsOpen O) {f : ℝ × E → F} (j m : ℕ)
    (hf : ContDiffOn ℝ (j + m : ℕ) f O) :
    ContDiffOn ℝ m (spatialJet j f) O := by
  induction j generalizing m with
  | zero =>
    rw [zero_add] at hf
    let L := (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.toContinuousLinearMap
    exact (L.contDiff.comp_contDiffOn hf).congr fun p _ => spatialJet_zero f p
  | succ j ih =>
    rw [show j + 1 + m = j + (m + 1) by omega] at hf
    have hc := ih (m + 1) hf
    rw [Nat.cast_succ] at hc
    have hd := (hc.fderiv_of_isOpen ho le_rfl).clm_comp
      (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ E))
    let L := (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (j+1) => E) F).symm.toContinuousLinearEquiv.toContinuousLinearMap
    refine (L.contDiff.comp_contDiffOn hd).congr ?_
    intro p hp
    have hg := (hc.contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp)
    have hcomp := (HasFDerivAt.comp (f := fun x => (p.1, x)) (g := spatialJet j f) p.2
      hg.hasFDerivAt (hasFDerivAt_prodMk_right p.1 p.2)).fderiv
    exact congrArg L hcomp

variable {a b : ℝ} {W : Set E} {k ℓ : ℕ∞} {z : ℝ × E → E}

private theorem joint_succ (hW : IsOpen W) {n : ℕ} (hn : (n : ℕ∞) + 1 ≤ k)
    (hz : SpatialRegular k (Icc a b ×ˢ W) z) {B : ℝ × E → E}
    (hb : ContDiffOn ℝ n B (Ioo a b ×ˢ W))
    (ht : ∀ j : ℕ, (j : ℕ∞) ≤ k → ∀ t ∈ Icc a b, ∀ x ∈ W,
      HasDerivWithinAt (fun s => spatialJet j z (s, x)) (spatialJet j B (t, x)) (Icc a b) t) :
    ContDiffOn ℝ (n + 1 : ℕ) z (Ioo a b ×ˢ W) := by
  have ho : IsOpen (Ioo a b ×ˢ W) := isOpen_Ioo.prod hW
  have hsub : Ioo a b ×ˢ W ⊆ Icc a b ×ˢ W := prod_mono Ioo_subset_Icc_self Subset.rfl
  have step (m j : ℕ) (h : j + m = n + 1) :
      ContDiffOn ℝ m (spatialJet j z) (Ioo a b ×ˢ W) := by
    induction m generalizing j with
    | zero =>
      rw [add_zero] at h
      rw [Nat.cast_zero, contDiffOn_zero]
      exact (hz.continuous_jet j (by rw [h, Nat.cast_succ]; exact hn)).mono hsub
    | succ m ih =>
      have hj : (j : ℕ∞) < k := lt_of_lt_of_le (by exact_mod_cast (show j < n + 1 by omega)) hn
      let L : (E [×(j + 1)]→L[ℝ] E) →L[ℝ] E →L[ℝ] (E [×j]→L[ℝ] E) := (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (j+1) => E) E).toContinuousLinearEquiv.toContinuousLinearMap
      have ha := spatialJet_joint ho j m (f := B) (by rwa [show j + m = n by omega])
      have hc : ContDiffOn ℝ m (fun p => L (spatialJet (j+1) z p)) (Ioo a b ×ˢ W) :=
        (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E [×(j+1)]→L[ℝ] E)
          (F := E →L[ℝ] (E [×j]→L[ℝ] E)) L).comp_contDiffOn (ih (j+1) (by omega))
      refine partials_succ ho ha hc ?_ ?_
      · intro p hp
        exact (ht j hj.le p.1 (Ioo_subset_Icc_self hp.1) p.2 hp.2).hasDerivAt
          (Icc_mem_nhds hp.1.1 hp.1.2)
      · intro p hp
        exact (hz.diff_jet j hj p (hsub hp)).hasFDerivAt
  have h₀ := step (n + 1) 0 (by omega)
  let L := (continuousMultilinearCurryFin0 ℝ E E).toContinuousLinearEquiv.toContinuousLinearMap
  refine (L.contDiff.comp_contDiffOn h₀).congr ?_
  intro p _
  simp [L, spatialJet_zero]

/-- Joint regularity comes from initial-data derivatives and the equation.
No derivative of the field with respect to time is required for `ℓ = 0`. -/
theorem joint_regularity {U : Set (ℝ × E)} {V : ℝ × E → E}
    (hW : IsOpen W) (hv : ContDiffOn ℝ ℓ V U)
    (hz : SpatialRegular k (Icc a b ×ˢ W) z)
    (hsol : ∀ x ∈ W, Solution U V (Icc a b) (fun t => z (t, x)))
    (ht : ∀ j : ℕ, (j : ℕ∞) ≤ k → ∀ t ∈ Icc a b, ∀ x ∈ W,
      HasDerivWithinAt (fun s => spatialJet j z (s, x))
        (spatialJet j (fun p => V (p.1, z p)) (t, x)) (Icc a b) t) :
    ContDiffOn ℝ (min k (ℓ + 1)) z (Ioo a b ×ˢ W) := by
  have fin (n : ℕ) (hn : (n : ℕ∞) ≤ min k (ℓ + 1)) : ContDiffOn ℝ n z (Ioo a b ×ˢ W) := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, contDiffOn_zero]
      exact hz.cont.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)
    | succ n ih =>
      have hi := ih ((Nat.cast_le.mpr (Nat.le_succ n)).trans hn)
      rw [Nat.cast_succ, le_min_iff] at hn
      have hℓ := (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp hn.2
      have hv' : ContDiffOn ℝ n V U := hv.of_le (by exact_mod_cast hℓ)
      have hb : ContDiffOn ℝ n (fun p => V (p.1, z p)) (Ioo a b ×ˢ W) :=
        hv'.comp (contDiffOn_fst.prodMk hi)
          fun p hp => (hsol p.2 hp.2).graph p.1 (Ioo_subset_Icc_self hp.1)
      exact joint_succ hW hn.1 hz hb ht
  norm_cast
  generalize he : min k (ℓ + 1) = m at fin ⊢
  cases m using ENat.recTopCoe with
  | top => exact contDiffOn_infty.mpr fun n => fin n le_top
  | coe n => exact_mod_cast fin n le_rfl

end Curvature.Optical
