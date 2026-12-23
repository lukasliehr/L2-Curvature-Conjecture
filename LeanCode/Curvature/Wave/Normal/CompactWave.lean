import Curvature.Wave.FinitePropagation
import Curvature.Wave.Normal.OneSide
import Curvature.Wave.Normal.Pull

/-!
# Compact smooth solutions with data at any time

Lemma `st:fd160-1:compact-wave`. For data at an interior time s the wave is first solved backward
to the first time r. The values at r are then used as data on the whole interval. By uniqueness
the forward wave is the backward one on `[r,s]`, so it has the prescribed data at s, and it is
the forward wave from s on `[s,b]`. No matching of the jets of two half strip solutions is needed.
-/

open Filter Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Wave.Normal

namespace NormalMetric

section Unique

variable {l Λ : ℝ} (N : NormalMetric 0 l Λ)

theorem system_regular : N.system.RegularOn l (slab l) := by
  have hs := strip_slab l
  exact ⟨N.lt,⟨univ,isOpen_univ,(inter_univ _).symm⟩,Regular.of_smooth N.lt (hs ▸ N.smooth_A₀),
    fun j => Regular.of_smooth N.lt (hs ▸ N.smooth_A j),(hs ▸ N.smooth_B).continuousOn,
    fun p hp => N.A₀_symm (hs ▸ hp),fun j p _ => N.A_symm j p⟩

theorem state_solves {u : Point 3 → ℝ} (hu : ContDiffOn ℝ ∞ u (strip 0 l)) :
    N.system.Solves l (slab l) (stateOf 0 l u) (N.forceOf (N.wave u)) := by
  intro p hp
  have hp' : p ∈ strip 0 l := by rwa [strip_slab]
  exact (N.solves_state isOpen_univ (hu.mono inter_subset_left)).mpr (fun _ _ => rfl) p
    ⟨hp',mem_univ _⟩

include N in
theorem state_regular {u : Point 3 → ℝ} (hu : ContDiffOn ℝ ∞ u (strip 0 l)) :
    Regular l (slab l) (stateOf 0 l u) := by
  refine Regular.of_smooth N.lt ?_
  rw [← strip_slab]
  exact (N.smooth_stateOf isOpen_univ (hu.mono inter_subset_left)).mono
    fun p hp => ⟨hp,mem_univ _⟩

theorem force_continuous {F : Point 3 → ℝ} (hF : ContDiffOn ℝ ∞ F (strip 0 l)) :
    ContinuousOn (N.forceOf F) (slab l) := by
  rw [← strip_slab]
  exact ((N.smooth_forceOf (W := univ) (hF.mono inter_subset_left)).mono
    fun p hp => ⟨hp,mem_univ _⟩).continuousOn

theorem strip_wave_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}
    (N : NormalMetric a b Λ) {u : Point 3 → E} (hu : ContDiffOn ℝ ∞ u (strip a b)) :
    ContDiffOn ℝ ∞ (N.wave u) (strip a b) :=
  (N.smooth_wave isOpen_univ (hu.mono inter_subset_left)).mono fun _ hp => ⟨hp,mem_univ _⟩

/-- Two smooth real functions with the same wave and the same data at 0 agree. -/
theorem strip_unique_real {u₁ u₂ : Point 3 → ℝ} (h₁ : ContDiffOn ℝ ∞ u₁ (strip 0 l))
    (h₂ : ContDiffOn ℝ ∞ u₂ (strip 0 l)) (h : ∀ p ∈ strip 0 l, N.wave u₁ p = N.wave u₂ p)
    (hi : ∀ x, u₁ (0,x) = u₂ (0,x)) (ht : ∀ x, timeD 0 l u₁ (0,x) = timeD 0 l u₂ (0,x)) :
    EqOn u₁ u₂ (strip 0 l) := by
  intro p hp
  have hs {q : Point 3} (hq : q ∈ slab l) : q ∈ strip 0 l := by rwa [strip_slab]
  have hD : closedCone l (√Λ * l + 1) √Λ p.2 ⊆ slab l := fun q hq => hq.1
  have hR : 0 < √Λ * l + 1 := by
    have := N.lt
    positivity
  have hc := cone_unique (S := N.system) (T := l) (R := √Λ * l + 1) (v := √Λ) (x₀ := p.2)
    N.system_regular hR (Real.sqrt_nonneg _) hD
    (mul_pos (by norm_num) (Real.rpow_pos_of_pos N.pos _))
    (N.coercive_order.1.trans N.coercive_order.2) (fun q hq => N.coercive (hs (hD hq)))
    (fun q hq => N.speed_sqrt (hs (hD hq))) (N.force_continuous (N.strip_wave_smooth h₁))
    (N.state_regular h₁) (N.state_solves h₁) (N.force_continuous (N.strip_wave_smooth h₂))
    (N.state_regular h₂) (N.state_solves h₂) (fun q hq => ?_) fun x _ => ?_
  · refine congrArg (fun z : Eucl 5 => z 0) (hc (show p ∈ cone _ _ _ _ from ⟨hp.1,?_⟩))
    rw [sub_self,norm_zero]
    have := mul_le_mul_of_nonneg_left hp.1.2 (Real.sqrt_nonneg Λ)
    linarith
  · unfold forceOf
    rw [h q (hs hq.1)]
  · ext i
    refine Fin.cases (hi x) (fun i => Fin.cases (ht x) (fun j => ?_) i) i
    change dx u₁ j (0,x) = dx u₂ j (0,x)
    unfold dx
    simp only [hi]

/-- The complex version. -/
theorem strip_unique {u₁ u₂ : Point 3 → ℂ} (h₁ : ContDiffOn ℝ ∞ u₁ (strip 0 l))
    (h₂ : ContDiffOn ℝ ∞ u₂ (strip 0 l)) (h : ∀ p ∈ strip 0 l, N.wave u₁ p = N.wave u₂ p)
    (hi : ∀ x, u₁ (0,x) = u₂ (0,x)) (ht : ∀ x, timeD 0 l u₁ (0,x) = timeD 0 l u₂ (0,x)) :
    EqOn u₁ u₂ (strip 0 l) := by
  have hp {p : Point 3} (hp : p ∈ strip 0 l) : p ∈ part 0 l (univ : Set (Point 3)) :=
    ⟨hp,mem_univ _⟩
  have k₁ : ContDiffOn ℝ ∞ u₁ (part 0 l univ) := h₁.mono inter_subset_left
  have k₂ : ContDiffOn ℝ ∞ u₂ (part 0 l univ) := h₂.mono inter_subset_left
  have key (L : ℂ →L[ℝ] ℝ) : EqOn (fun q => L (u₁ q)) (fun q => L (u₂ q)) (strip 0 l) := by
    refine N.strip_unique_real (L.contDiff.comp_contDiffOn h₁) (L.contDiff.comp_contDiffOn h₂)
      (fun p h' => ?_) (fun x => congrArg L (hi x)) fun x => ?_
    · rw [N.wave_clm isOpen_univ k₁ (hp h') L,N.wave_clm isOpen_univ k₂ (hp h') L,h p h']
    · have h0 : ((0,x) : Point 3) ∈ strip 0 l := ⟨left_mem_Icc.mpr N.lt.le,mem_univ _⟩
      rw [timeD_clm N.lt isOpen_univ (hp h0) (k₁.differentiableOn (by simp)) L,
        timeD_clm N.lt isOpen_univ (hp h0) (k₂.differentiableOn (by simp)) L,ht x]
  exact fun p h' => Complex.ext (key Complex.reCLM h') (key Complex.imCLM h')

end Unique

section Cap

variable {a b s ε l Λ R₀ : ℝ} (N : NormalMetric a b Λ)

/-- Uniqueness in the time direction ε from the time s. -/
theorem unique_from (h : TimeMap 0 l a b s ε) {u₁ u₂ : Point 3 → ℂ}
    (h₁ : ContDiffOn ℝ ∞ u₁ (strip a b)) (h₂ : ContDiffOn ℝ ∞ u₂ (strip a b))
    (he : ∀ p ∈ strip a b, N.wave u₁ p = N.wave u₂ p) (hi : ∀ x, u₁ (s,x) = u₂ (s,x))
    (ht : ∀ x, timeD a b u₁ (s,x) = timeD a b u₂ (s,x)) {q : ℝ} (hq : q ∈ Icc 0 l) (x : Eucl 3) :
    u₁ (s + ε * q,x) = u₂ (s + ε * q,x) := by
  have k₁ : ContDiffOn ℝ ∞ u₁ (part a b univ) := h₁.mono inter_subset_left
  have k₂ : ContDiffOn ℝ ∞ u₂ (part a b univ) := h₂.mono inter_subset_left
  have hz (x : Eucl 3) : tau s ε ((0,x) : Point 3) = (s,x) := Prod.ext (by simp [tau]) rfl
  have h0 (x : Eucl 3) : ((0,x) : Point 3) ∈ part 0 l (tau s ε ⁻¹' univ) :=
    ⟨⟨left_mem_Icc.mpr h.lt.le,mem_univ _⟩,mem_univ _⟩
  refine (N.pull h).strip_unique (h.smooth_strip h₁) (h.smooth_strip h₂) (fun p hp => ?_)
    (fun x => ?_) (fun x => ?_) (show ((q,x) : Point 3) ∈ strip 0 l from ⟨hq,mem_univ _⟩)
  · rw [N.pull_wave h isOpen_univ k₁ ⟨hp,mem_univ _⟩,N.pull_wave h isOpen_univ k₂ ⟨hp,mem_univ _⟩]
    exact he _ ⟨h.maps _ hp.1,mem_univ _⟩
  · rw [hz,hi]
  · rw [h.timeD isOpen_univ (k₁.differentiableOn (by simp)) (h0 x),
      h.timeD isOpen_univ (k₂.differentiableOn (by simp)) (h0 x),hz,ht]

variable (hR : 0 < R₀) {v w : Eucl 3 → ℂ} (hv : ContDiff ℝ ∞ v)
  (hw : ContDiff ℝ ∞ w) {F : Point 3 → ℂ} (hF : ContDiffOn ℝ ∞ F (strip a b))
  (hv₀ : ∀ x, R₀ ≤ ‖x‖ → v x = 0) (hw₀ : ∀ x, R₀ ≤ ‖x‖ → w x = 0)
  (hF₀ : ∀ t ∈ Icc a b, ∀ x, R₀ ≤ ‖x‖ → F (t,x) = 0)
include hR hv hw hF hv₀ hw₀ hF₀

/-- The solution from one end of the interval, in either time direction. -/
theorem end_solution (h : TimeMap 0 l a b s ε) (h' : TimeMap a b 0 l (-(ε * s)) ε) :
    ∃ u : Point 3 → ℂ, ContDiffOn ℝ ∞ u (strip a b) ∧ (∀ p ∈ strip a b, N.wave u p = F p) ∧
      (∀ x, u (s,x) = v x) ∧ (∀ x, timeD a b u (s,x) = N.n (s,x) • w x) ∧
      ∀ t ∈ Icc a b, ∀ x, R₀ + 6 * Λ ^ 5 * l + 1 ≤ ‖x‖ → u (t,x) = 0 := by
  have hz (x : Eucl 3) : tau s ε ((0,x) : Point 3) = (s,x) := Prod.ext (by simp [tau]) rfl
  have hz' (x : Eucl 3) : tau (-(ε * s)) ε ((s,x) : Point 3) = (0,x) :=
    Prod.ext (by simp [tau]) rfl
  obtain ⟨u,hu,he,hu₀,hu₁,hs⟩ := (N.pull h).compact_one_side hR hv
    (hw.const_smul ε : ContDiff ℝ ∞ fun x => ε • w x) (h.smooth_strip hF) hv₀
    (fun x hx => by rw [hw₀ x hx,smul_zero]) fun t ht x hx => hF₀ _ (h.maps t ht) x hx
  let U : Point 3 → ℂ := fun p => u (tau (-(ε * s)) ε p)
  have hU : ContDiffOn ℝ ∞ U (strip a b) := h'.smooth_strip hu
  have hU' : ContDiffOn ℝ ∞ U (part a b univ) := hU.mono inter_subset_left
  have hb : (fun q => U (tau s ε q)) = u := funext fun q => congrArg u (tau_inv' h.sign q)
  refine ⟨U,hU,fun p hp => ?_,fun x => ?_,fun x => ?_,fun t ht x hx => ?_⟩
  · have hq : tau (-(ε * s)) ε p ∈ strip 0 l := ⟨h'.maps _ hp.1,mem_univ _⟩
    have hw := N.pull_wave h isOpen_univ hU' (p := tau (-(ε * s)) ε p) ⟨hq,mem_univ _⟩
    rw [hb,he _ hq,tau_inv h.sign] at hw
    exact hw.symm
  · change u (tau (-(ε * s)) ε (s,x)) = v x
    rw [hz',hu₀]
  · have h0 : ((0,x) : Point 3) ∈ part 0 l (tau s ε ⁻¹' univ) :=
      ⟨⟨left_mem_Icc.mpr h.lt.le,mem_univ _⟩,mem_univ _⟩
    have hd := h.timeD isOpen_univ (hU'.differentiableOn (by simp)) h0
    rw [hb,hz] at hd
    have hn : (N.pull h).n (0,x) = N.n (s,x) := congrArg N.n (hz x)
    have hp : ((0,x) : Point 3) ∈ strip 0 l := h0.1
    have h₁ := (inv_smul_eq_iff₀ ((N.pull h).n_pos hp).ne').mp (hu₁ x)
    rw [hn,hd] at h₁
    have h₂ := congrArg (fun z : ℂ => ε • z) h₁
    change ε • ε • timeD a b U (s,x) = ε • N.n (s,x) • ε • w x at h₂
    rw [smul_smul,h.sign,one_smul,smul_comm (N.n (s,x)) ε (w x),smul_smul,h.sign,one_smul] at h₂
    exact h₂
  · exact hs _ (h'.maps t ht) x hx

/-- Lemma `st:fd160-1:compact-wave`. -/
theorem compact_wave (hs : s ∈ Icc a b) :
    ∃ u : Point 3 → ℂ, ContDiffOn ℝ ∞ u (strip a b) ∧ (∀ p ∈ strip a b, N.wave u p = F p) ∧
      (∀ x, u (s,x) = v x) ∧ (∀ x, (N.n (s,x))⁻¹ • timeD a b u (s,x) = w x) ∧
      ∀ t ∈ Icc a b, ∀ x, R₀ + 6 * Λ ^ 5 * (b - a) + 1 ≤ ‖x‖ → u (t,x) = 0 := by
  have hΛ : 0 ≤ 6 * Λ ^ 5 := by
    have := N.pos
    positivity
  have hu {z z' : ℂ} {x : Eucl 3} (h : z = N.n (s,x) • z') : (N.n (s,x))⁻¹ • z = z' :=
    (inv_smul_eq_iff₀ (N.n_pos ⟨hs,mem_univ _⟩).ne').mpr h
  have fwd {r b' : ℝ} (hr : r < b') : TimeMap 0 (b' - r) r b' r 1 ∧
      TimeMap r b' 0 (b' - r) (-(1 * r)) 1 :=
    ⟨⟨sub_pos.mpr hr,one_mul 1,fun q hq => ⟨by linarith [hq.1],by linarith [hq.2]⟩⟩,
      ⟨hr,one_mul 1,fun q hq => ⟨by linarith [hq.1],by linarith [hq.2]⟩⟩⟩
  rcases hs.1.eq_or_lt with rfl | hr
  · obtain ⟨h,h'⟩ := fwd N.lt
    obtain ⟨u,h₁,h₂,h₃,h₄,h₅⟩ := N.end_solution hR hv hw hF hv₀ hw₀ hF₀ h h'
    exact ⟨u,h₁,h₂,h₃,fun x => hu (h₄ x),h₅⟩
  -- the backward solution on the first part
  have hsub : Icc a s ⊆ Icc a b := Icc_subset_Icc le_rfl hs.2
  have hsub' : strip a s ⊆ strip a b := prod_mono hsub subset_rfl
  have back : TimeMap 0 (s - a) a s s (-1) ∧ TimeMap a s 0 (s - a) (-(-1 * s)) (-1) :=
    ⟨⟨sub_pos.mpr hr,by norm_num,fun q hq => ⟨by linarith [hq.2],by linarith [hq.1]⟩⟩,
      ⟨hr,by norm_num,fun q hq => ⟨by linarith [hq.2],by linarith [hq.1]⟩⟩⟩
  obtain ⟨p,p₁,p₂,p₃,p₄,p₅⟩ := (N.sub hr hsub).end_solution hR hv hw (hF.mono hsub') hv₀ hw₀
    (fun t ht => hF₀ t (hsub ht)) back.1 back.2
  -- its values at the first time are data for the whole interval
  have ha : a ∈ Icc a s := left_mem_Icc.mpr hr.le
  have hi : ContDiff ℝ ∞ (fun x : Eucl 3 => ((a,x) : Point 3)) := contDiff_const.prodMk contDiff_id
  have hcap {g : Point 3 → ℂ} (hg : ContDiffOn ℝ ∞ g (strip a s)) :
      ContDiff ℝ ∞ fun x : Eucl 3 => g (a,x) :=
    contDiffOn_univ.mp (hg.comp hi.contDiffOn fun x _ => ⟨ha,mem_univ _⟩)
  have q₁ : ContDiffOn ℝ ∞ p (part a s univ) := p₁.mono inter_subset_left
  have hd : ContDiffOn ℝ ∞ (fun z => (N.n z)⁻¹ • timeD a s p z) (strip a s) :=
    ((N.smooth_n.mono hsub').inv fun z hz => (N.n_pos (hsub' hz)).ne').smul
      ((smooth_timeD hr isOpen_univ q₁).mono fun z hz => ⟨hz,mem_univ _⟩)
  let ρ := R₀ + 6 * Λ ^ 5 * (s - a) + 1
  have hρ : R₀ + 1 ≤ ρ := by
    have := mul_nonneg hΛ (sub_pos.mpr hr).le
    change R₀ + 1 ≤ R₀ + 6 * Λ ^ 5 * (s - a) + 1
    linarith
  have hz : ∀ x : Eucl 3, ρ + 1 ≤ ‖x‖ → (N.n (a,x))⁻¹ • timeD a s p (a,x) = 0 := by
    intro x hx
    have hW : IsOpen {q : Point 3 | ρ < ‖q.2‖} := isOpen_lt continuous_const continuous_snd.norm
    have hd : timeD a s p (a,x) = 0 :=
      (timeD_congr hW (p := (a,x)) ⟨⟨ha,mem_univ _⟩,show ρ < ‖x‖ by linarith⟩
        (g := fun _ => 0) fun q hq => p₅ q.1 hq.1.1 q.2 (le_of_lt hq.2)).trans
          (congrFun (derivWithin_const (Icc a s) (0:ℂ)) a)
    rw [hd,smul_zero]
  obtain ⟨h,h'⟩ := fwd N.lt
  obtain ⟨u,u₁,u₂,u₃,u₄,-⟩ := N.end_solution (R₀ := ρ + 1) (by linarith) (hcap p₁) (hcap hd) hF
    (fun x hx => p₅ a ha x (by linarith)) hz (fun t ht x hx => hF₀ t ht x (by linarith)) h h'
  have k : ContDiffOn ℝ ∞ u (part a b univ) := u₁.mono inter_subset_left
  -- the two waves agree on the first part
  have hw' : ∀ z ∈ strip a s, (N.sub hr hsub).wave u z = (N.sub hr hsub).wave p z := by
    intro z hz
    rw [N.sub_wave hr hsub isOpen_univ k ⟨hz,mem_univ _⟩,u₂ z (hsub' hz),p₂ z hz]
  have he : EqOn u p (strip a s) := by
    intro z hz
    have hq : z.1 - a ∈ Icc 0 (s - a) := ⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩
    have := (N.sub hr hsub).unique_from (fwd hr).1 (u₁.mono hsub') p₁ hw' u₃ (fun x => ?_) hq z.2
    · simpa using this
    · rw [timeD_restrict hr hsub isOpen_univ (k.differentiableOn (by simp))
        ⟨⟨ha,mem_univ _⟩,mem_univ _⟩,u₄ x,
        smul_inv_smul₀ (N.n_pos (hsub' ⟨ha,mem_univ _⟩)).ne']
  have hsm : ∀ x : Eucl 3, ((s,x) : Point 3) ∈ strip a s :=
    fun x => ⟨right_mem_Icc.mpr hr.le,mem_univ _⟩
  have hv₁ : ∀ x, u (s,x) = v x := fun x => (he (hsm x)).trans (p₃ x)
  have hw₁ : ∀ x, timeD a b u (s,x) = N.n (s,x) • w x := by
    intro x
    rw [← timeD_restrict hr hsub isOpen_univ (k.differentiableOn (by simp)) ⟨hsm x,mem_univ _⟩,
      timeD_congr isOpen_univ ⟨hsm x,mem_univ _⟩ (fun z hz => he hz.1)]
    exact p₄ x
  refine ⟨u,u₁,u₂,hv₁,fun x => hu (hw₁ x),fun t ht x hx => ?_⟩
  rcases le_or_gt t s with hts | hts
  · refine (he (show ((t,x) : Point 3) ∈ strip a s from ⟨⟨ht.1,hts⟩,mem_univ _⟩)).trans
      (p₅ t ⟨ht.1,hts⟩ x (le_trans ?_ hx))
    have := mul_le_mul_of_nonneg_left (show s - a ≤ b - a by linarith [hs.2]) hΛ
    linarith
  -- the forward wave from s gives the support on the second part
  have hsb : s < b := hts.trans_le ht.2
  have hs₁ : Icc s b ⊆ Icc a b := Icc_subset_Icc hs.1 le_rfl
  have hs₂ : strip s b ⊆ strip a b := prod_mono hs₁ subset_rfl
  have hsc : ∀ x : Eucl 3, ((s,x) : Point 3) ∈ part s b (univ : Set (Point 3)) :=
    fun x => ⟨⟨left_mem_Icc.mpr hsb.le,mem_univ _⟩,mem_univ _⟩
  obtain ⟨f,f₁,f₂,f₃,f₄,f₅⟩ := (N.sub hsb hs₁).end_solution hR hv hw (hF.mono hs₂) hv₀ hw₀
    (fun t ht => hF₀ t (hs₁ ht)) (fwd hsb).1 (fwd hsb).2
  have hq : t - s ∈ Icc 0 (b - s) := ⟨by linarith,by linarith [ht.2]⟩
  have huf := (N.sub hsb hs₁).unique_from (fwd hsb).1 (u₁.mono hs₂) f₁ (fun z hz => ?_)
    (fun x => (hv₁ x).trans (f₃ x).symm) (fun x => ?_) hq x
  · have h₁ : u (t,x) = f (t,x) := by simpa using huf
    refine h₁.trans (f₅ t ⟨hts.le,ht.2⟩ x (le_trans ?_ hx))
    have := mul_le_mul_of_nonneg_left (show b - s ≤ b - a by linarith) hΛ
    linarith
  · rw [N.sub_wave hsb hs₁ isOpen_univ k ⟨hz,mem_univ _⟩,u₂ z (hs₂ hz),f₂ z hz]
  · rw [timeD_restrict hsb hs₁ isOpen_univ (k.differentiableOn (by simp)) (hsc x),hw₁ x]
    exact (f₄ x).symm

end Cap
end NormalMetric
end Curvature.Wave.Normal
