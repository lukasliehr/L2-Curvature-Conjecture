import Curvature.Parabolic.Path.Spatial
import Curvature.Parabolic.Background

/-!
# Higher derivatives of substitution on continuous paths

Lemma 20.8, `st:fd022-1:path-substitution`, part04.tex lines 5559–5632.
We induct on the number of remaining derivatives, simultaneously for
all orders of the spatial jet. The derivative of jet `m` is obtained by
currying the first argument of jet `m+1`. No time derivative is used.
-/

open Filter Set
open scoped Topology ContDiff

noncomputable section

namespace Curvature.Parabolic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ∞} {U : Set (ℝ × E)} {G : ℝ × E → F} {a b : ℝ}

/-- Postcomposition by a fixed linear map is bounded on continuous paths. -/
private theorem postcompose {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n : ℕ∞ω} (L : F →L[ℝ] Y) (hc : ContinuousOn G U)
    (hs : ContDiffOn ℝ n (substitute a b G) (pathDomain a b U)) :
    ContDiffOn ℝ n (substitute a b (L ∘ G)) (pathDomain a b U) := by
  refine ((L.compLeftContinuous ℝ (Icc a b)).contDiff.comp_contDiffOn hs).congr ?_
  intro p hp
  apply ContinuousMap.ext
  intro t
  rw [substitute_apply (L.continuous.comp_continuousOn hc) hp]
  change L (G (t, p t)) = L (substitute a b G p t)
  rw [substitute_apply hc hp]

private theorem substitute_succ {H : ℝ × E → E →L[ℝ] F} (hU : IsOpen U)
    (hG : ContinuousOn G U) (hH : ContinuousOn H U)
    (hd : ∀ z ∈ U, HasFDerivAt (fun x => G (z.1, x)) (H z) z.2)
    {n : ℕ} (h : ContDiffOn ℝ n (substitute a b H) (pathDomain a b U)) :
    ContDiffOn ℝ (n + 1 : ℕ) (substitute a b G) (pathDomain a b U) := by
  have hd' := fun p hp => hasFDerivAt_substitute hU hG hH hd (a := a) (b := b) (p := p) hp
  rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen (isOpen_pathDomain a b hU)]
  refine ⟨fun p hp => (hd' p hp).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  have hc := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := C(Icc a b, E →L[ℝ] F))
    (F := C(Icc a b, E) →L[ℝ] C(Icc a b, F)) (n := (n : ℕ∞ω))
    (coefficientMap (J := Icc a b) (E := E) (F := F))
  exact (hc.comp_contDiffOn h).congr fun p hp => (hd' p hp).fderiv

private theorem substitute_spatialJet (h : SpatialRegular k U G) (hU : IsOpen U)
    (a b : ℝ) (n m : ℕ) (hmn : (m : ℕ∞) + n ≤ k) :
    ContDiffOn ℝ n (substitute a b (spatialJet m G)) (pathDomain a b U) := by
  induction n generalizing m with
  | zero =>
    simp only [Nat.cast_zero, add_zero] at hmn
    rw [Nat.cast_zero, contDiffOn_zero]
    exact continuousOn_substitute a b (h.continuous_jet m hmn)
  | succ n ih =>
    have hmn' : ((m + 1 : ℕ) : ℕ∞) + n ≤ k := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_succ, add_assoc,
        add_comm (1 : ℕ∞)] using hmn
    have hm : ((m + 1 : ℕ) : ℕ∞) ≤ k := le_trans le_self_add hmn'
    have hm' : (m : ℕ∞) < k := (Nat.cast_lt.mpr (Nat.lt_succ_self m)).trans_le hm
    let L : (E [×(m + 1)]→L[ℝ] F) →L[ℝ] E →L[ℝ] (E [×m]→L[ℝ] F) :=
      (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (m + 1) => E) F).toContinuousLinearEquiv.toContinuousLinearMap
    have hc := h.continuous_jet (m + 1) hm
    have hi := postcompose (F := E [×(m + 1)]→L[ℝ] F)
      (Y := E →L[ℝ] (E [×m]→L[ℝ] F)) L hc (ih (m + 1) hmn')
    refine substitute_succ (H := L ∘ spatialJet (m + 1) G) hU (h.continuous_jet m hm'.le)
      (L.continuous.comp_continuousOn hc) ?_ hi
    intro z hz
    exact (h.diff_jet m hm' z hz).hasFDerivAt

/-- All finite orders at once, including the case of unrestricted smoothness. -/
theorem SpatialRegular.contDiffOn_substitute (h : SpatialRegular k U G) (hU : IsOpen U)
    (a b : ℝ) : ContDiffOn ℝ k (substitute a b G) (pathDomain a b U) := by
  have hfin (n : ℕ) (hn : (n : ℕ∞) ≤ k) :
      ContDiffOn ℝ n (substitute a b G) (pathDomain a b U) := by
    let L := (continuousMultilinearCurryFin0 ℝ E F).toContinuousLinearEquiv.toContinuousLinearMap
    have hs := postcompose L (h.continuous_jet 0 (by simp))
      (substitute_spatialJet h hU a b n 0 (by simpa using hn))
    have he : L ∘ spatialJet 0 G = G := by
      funext z
      simp [L, spatialJet_zero]
    rwa [he] at hs
  cases k using ENat.recTopCoe with
  | top => exact contDiffOn_infty.mpr fun n => hfin n le_top
  | coe k => exact_mod_cast hfin k le_rfl

/-- Autonomous fields require no additional mixed-derivative information. -/
theorem spatialRegular_autonomous {O : Set E} (hO : IsOpen O) {H : E → F}
    (hH : ContDiffOn ℝ k H O) :
    SpatialRegular k (univ ×ˢ O) (fun z => H z.2) where
  cont := hH.continuousOn.comp continuous_snd.continuousOn fun _ hz => hz.2
  continuous_jet j hj := by
    have hc : ContinuousOn (iteratedFDeriv ℝ j H) O :=
      (hH.continuousOn_iteratedFDerivWithin (by exact_mod_cast hj) hO.uniqueDiffOn).congr
        (iteratedFDerivWithin_of_isOpen j hO).symm
    exact hc.comp continuous_snd.continuousOn fun _ hz => hz.2
  diff_jet j hj z hz :=
    (hH.contDiffAt (hO.mem_nhds hz.2)).differentiableAt_iteratedFDeriv (by exact_mod_cast hj)

theorem smooth_autonomous_substitute (a b : ℝ) {O : Set E} (hO : IsOpen O) {H : E → F}
    (hH : ContDiffOn ℝ ∞ H O) :
    ContDiffOn ℝ ∞ (fun p : C(Icc a b, E) => ContinuousMap.mkD (fun t => H (p t)) 0)
      {p | ∀ t, p t ∈ O} := by
  have h := (spatialRegular_autonomous (k := ⊤) hO hH).contDiffOn_substitute
    (isOpen_univ.prod hO) a b
  exact h.mono (fun _ hp t => ⟨mem_univ _, hp t⟩)

end Curvature.Parabolic
