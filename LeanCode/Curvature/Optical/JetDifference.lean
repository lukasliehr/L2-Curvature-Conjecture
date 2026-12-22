import Curvature.Optical.JetProducts
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Uniform differences of jets of smooth substitutions

The comparison set can be disconnected. At order zero use local
Lipschitz estimates on a compact set. At successive orders differentiate
the two compositions separately. The source space is quantified after
the constant, as required for `st:fd094-2:positive-maps`.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.JetProducts

open Graph.JetBound (finite)

variable {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {m : ℕ} {u v : E → F} {x : E} {D : ℝ} {K O : Set F} {f : F → G}

theorem compact (ho : IsOpen O) (hk : IsCompact K) (hko : K ⊆ O)
    (hf : ContDiffOn ℝ ∞ f O) (m : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ z ∈ K, jet m f z ≤ B := by
  obtain ⟨B,hB,h⟩ := (Graph.JetBound.compact (fun i : K => i.val)
    ho hk hko hf (fun i => i.property) m).uniform
  exact ⟨B,hB,fun z hz => jet_le fun k hk' => (h ⟨z,hz⟩ k hk').trans_eq (mul_one _)⟩

theorem derivative : jet m (fderiv ℝ u) x ≤ jet (m+1) u x := by
  refine jet_le fun k hk => ?_
  rw [norm_iteratedFDeriv_fderiv]
  exact term (Nat.succ_le_succ hk)

theorem congr (h : u =ᶠ[𝓝 x] v) (m : ℕ) : jet m u x = jet m v x := by
  unfold jet
  exact congrArg _ (show (fun j => ‖iteratedFDeriv ℝ j u x‖) =
    (fun j => ‖iteratedFDeriv ℝ j v x‖) from
    funext fun j => congrArg norm (h.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds)

theorem add (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) (m : ℕ) :
    jet m (u + v) x ≤ jet m u x + jet m v x := by
  refine jet_le fun k hk => ?_
  rw [iteratedFDeriv_add_apply (hu.of_le (finite k)) (hv.of_le (finite k))]
  exact (norm_add_le _ _).trans (add_le_add (term hk) (term hk))

theorem compose_linear {a : E → F →L[ℝ] G} {b : E → E →L[ℝ] F}
    (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) (m : ℕ) :
    jet m (fun y => (a y).comp (b y)) x ≤ 2^m * jet m a x * jet m b x := by
  have h₁ : 0 ≤ jet m a x := nonneg
  have h₂ : 0 ≤ jet m b x := nonneg
  refine (bilinear (ContinuousLinearMap.compL ℝ E F G) ha hb m).trans ?_
  have h := ContinuousLinearMap.norm_compL_le ℝ E F G
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2:ℝ)^m)).trans_eq (mul_one _)) h₁) h₂

theorem split_derivative (ho : IsOpen O) (hf : ContDiffOn ℝ ∞ f O)
    (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) (h₁ : u x ∈ O) (h₂ : v x ∈ O)
    (m : ℕ) :
    jet m (fderiv ℝ (f ∘ u - f ∘ v)) x ≤
      2^m * jet m (fderiv ℝ f ∘ u - fderiv ℝ f ∘ v) x * jet (m+1) u x +
      2^m * jet m (fderiv ℝ f ∘ v) x * jet (m+1) (u - v) x := by
  let a := fderiv ℝ f ∘ u
  let b := fderiv ℝ f ∘ v
  have ha : ContDiffAt ℝ ∞ a x :=
    ((hf.contDiffAt (ho.mem_nhds h₁)).fderiv_right (by simp)).comp x hu
  have hb : ContDiffAt ℝ ∞ b x :=
    ((hf.contDiffAt (ho.mem_nhds h₂)).fderiv_right (by simp)).comp x hv
  have hc : ContDiffAt ℝ ∞ (fderiv ℝ u) x := hu.fderiv_right (by simp)
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (u - v)) x := (hu.sub hv).fderiv_right (by simp)
  have he : fderiv ℝ (f ∘ u - f ∘ v) =ᶠ[𝓝 x]
      (fun y => ((a-b) y).comp (fderiv ℝ u y)) +
      (fun y => (b y).comp (fderiv ℝ (u-v) y)) := by
    filter_upwards [(hu.of_le (finite 1)).eventually (by simp),
      (hv.of_le (finite 1)).eventually (by simp),
      hu.continuousAt.eventually (ho.eventually_mem h₁),
      hv.continuousAt.eventually (ho.eventually_mem h₂)] with y h h' hy hy'
    have hdu := h.differentiableAt (by simp)
    have hdv := h'.differentiableAt (by simp)
    have hfu := (hf.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)
    have hfv := (hf.contDiffAt (ho.mem_nhds hy')).differentiableAt (by simp)
    rw [fderiv_sub (hfu.comp y hdu) (hfv.comp y hdv),fderiv_comp y hfu hdu,
      fderiv_comp y hfv hdv,Pi.add_apply,fderiv_sub hdu hdv]
    ext w
    simp only [a,b,Function.comp_apply,Pi.sub_apply,_root_.add_apply,_root_.sub_apply,
      ContinuousLinearMap.comp_apply,map_sub]
    abel
  rw [congr he m]
  refine (add ((ha.sub hb).clm_comp hc) (hb.clm_comp hd) m).trans (add_le_add
    ((compose_linear (ha.sub hb) hc m).trans (mul_le_mul_of_nonneg_left derivative ?_))
    ((compose_linear hb hd m).trans (mul_le_mul_of_nonneg_left derivative ?_)))
  · exact mul_nonneg (by positivity) nonneg
  · exact mul_nonneg (by positivity) nonneg


private theorem lip (ho : IsOpen O) (hk : IsCompact K) (hko : K ⊆ O)
    (hf : ContDiffOn ℝ ∞ f O) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ z ∈ K, ∀ w ∈ K, ‖f z - f w‖ ≤ L * ‖z - w‖ := by
  have hl : LocallyLipschitzOn K f := by
    intro z hz
    obtain ⟨B,V,hV,hB⟩ :=
      ((hf.contDiffAt (ho.mem_nhds (hko hz))).of_le (finite 1)).exists_lipschitzOnWith
    exact ⟨B,V,mem_nhdsWithin_of_mem_nhds hV,hB⟩
  obtain ⟨L,hL⟩ := hl.exists_lipschitzOnWith_of_compact hk
  exact ⟨max 1 (L:ℝ),le_max_left _ _,fun _ hz _ hw =>
    (hL.norm_sub_le hz hw).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩

private theorem next_bound {A B D W : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hD : 1 ≤ D) (hw : 0 ≤ W) {a b c d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (ha' : a ≤ A * W) (hb' : b ≤ D) (hc' : c ≤ C m * D^m * B) (hd' : d ≤ W) :
    2^m * a * b + 2^m * c * d ≤ (2^m * (A * D + C m * D^m * B)) * W := by
  have := zero_le_one.trans (one_le m)
  have := zero_le_one.trans hA
  have := zero_le_one.trans hB
  have := zero_le_one.trans hD
  calc
    _ ≤ 2^m * (A * W) * D + 2^m * (C m * D^m * B) * W := by gcongr
    _ = _ := by ring

/-- Neither a dimension bound on the source nor a path in the comparison
set joining the two input values is needed. -/
theorem difference (ho : IsOpen O) (hk : IsCompact K) (hko : K ⊆ O)
    (hf : ContDiffOn ℝ ∞ f O) (m : ℕ) (hD : 1 ≤ D) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {u v : X → F} {x : X}, ContDiffAt ℝ ∞ u x → ContDiffAt ℝ ∞ v x →
      u x ∈ K → v x ∈ K → jet m u x ≤ D → jet m v x ≤ D →
      jet m (f ∘ u - f ∘ v) x ≤ A * jet m (u - v) x := by
  induction m generalizing G with
  | zero =>
    obtain ⟨L,hL,hl⟩ := lip ho hk hko hf
    refine ⟨L,hL,?_⟩
    intro X _ _ u v x _ _ h₁ h₂ _ _
    refine jet_le fun j hj => ?_
    rw [Nat.eq_zero_of_le_zero hj,norm_iteratedFDeriv_zero]
    exact (hl _ h₁ _ h₂).trans (mul_le_mul_of_nonneg_left
      (value (u := u - v) (x := x)) (zero_le_one.trans hL))
  | succ m ih =>
    have hf' := hf.fderiv_of_isOpen ho (by simp : (∞:ℕ∞ω)+1 ≤ ∞)
    obtain ⟨A,hA,h⟩ := ih hf'
    obtain ⟨B,hB,hb⟩ := compact ho hk hko hf' m
    obtain ⟨L,hL,hl⟩ := lip ho hk hko hf
    let T := 2^m * (A * D + C m * D^m * B)
    refine ⟨max L T,hL.trans (le_max_left _ _),?_⟩
    intro X _ _ u v x hu hv h₁ h₂ h₃ h₄
    have hw : 0 ≤ jet (m+1) (u-v) x := nonneg
    refine jet_le fun j hj => ?_
    cases j with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      exact (hl _ h₁ _ h₂).trans (mul_le_mul (le_max_left _ _) (value (u := u-v) (x := x))
        (norm_nonneg _) ((zero_le_one.trans hL).trans (le_max_left _ _)))
    | succ k =>
      rw [← norm_iteratedFDeriv_fderiv]
      have h₅ := (mono (Nat.le_succ m)).trans h₃
      have h₆ := (mono (Nat.le_succ m)).trans h₄
      have ha' := h hu hv h₁ h₂ h₅ h₆
      have hc' := composition (hf'.contDiffAt (ho.mem_nhds (hko h₂))) hv hD h₆ (hb _ h₂)
      refine (term (Nat.le_of_succ_le_succ hj)).trans
        ((split_derivative ho hf hu hv (hko h₁) (hko h₂) m).trans
          (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right L T) hw)))
      exact next_bound hA hB hD hw nonneg nonneg
        (ha'.trans (mul_le_mul_of_nonneg_left (mono (Nat.le_succ m)) (zero_le_one.trans hA)))
        h₃ hc' le_rfl

end Curvature.Optical.JetProducts
