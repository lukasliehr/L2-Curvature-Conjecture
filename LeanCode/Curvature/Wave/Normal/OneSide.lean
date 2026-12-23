import Curvature.Calculus.Cutoff
import Curvature.Wave.Centered.Shift
import Curvature.Wave.CompactEvolution
import Curvature.Wave.EuclideanCone.Regular
import Curvature.Wave.Normal.Classical
import Curvature.Wave.Normal.Extension

/-!
# Compact smooth solutions from an initial cap

Lemma `st:fd160-1:compact-one-side`. The blocks of the normal system are interpolated with the
identity by a cutoff in space. The new coefficients are constant outside a ball, so the bounded
coefficient theorem gives a smooth solution of compact support, with speed at most `6Λ⁵`. Where the
cutoff is not 1 the solution vanishes locally, so it solves the original system, and the constraint
gives the wave equation.
-/

open Filter Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Wave.Normal

theorem strip_slab (l : ℝ) : strip 0 l = slab l := by
  ext p
  simp [slab,strip]

/-- The partial derivatives of a smooth function vanishing for `R ≤ ‖x‖` vanish there. -/
theorem partial_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    {v : Eucl d → E} (hv : ContDiff ℝ ∞ v) {R : ℝ} (hR : 0 < R) (h : ∀ x, R ≤ ‖x‖ → v x = 0)
    (x : Eucl d) (hx : R ≤ ‖x‖) : fderiv ℝ v x = 0 := by
  have ho : ∀ y : Eucl d, y ∈ (closedBall (0 : Eucl d) R)ᶜ → fderiv ℝ v y = 0 := by
    intro y hy
    have he : v =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz
      exact h z (by simpa using (not_le.mp fun h' => hz (by simpa using h')).le)
    rw [he.fderiv_eq]
    exact fderiv_const_apply 0
  have hc : x ∈ closure (closedBall (0 : Eucl d) R)ᶜ := by
    rw [closure_compl,interior_closedBall _ hR.ne']
    simpa using hx
  have hs : IsClosed {y | fderiv ℝ v y = 0} :=
    isClosed_eq (hv.continuous_fderiv (by simp)) continuous_const
  exact hs.closure_subset_iff.mpr ho hc

namespace NormalMetric

variable {l Λ : ℝ} (N : NormalMetric 0 l Λ) {χ : Point 3 → ℝ} {r : ℝ}

include N in
theorem coercive_order : 1 / 2 * Λ ^ (-(5/2:ℝ)) ≤ 1 ∧ 1 ≤ 2 * Λ ^ (5/2:ℝ) := by
  have h₁ : Λ ^ (-(5/2:ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos N.one_le (by norm_num)
  have h₂ : 1 ≤ Λ ^ (5/2:ℝ) := Real.one_le_rpow N.one_le (by norm_num)
  exact ⟨by linarith,by linarith⟩

/-- The interpolated normal system has bounded coefficients. -/
theorem extended_bounded (hχ : ContDiffOn ℝ ∞ χ (strip 0 l))
    (h₁ : ∀ p ∈ strip 0 l, χ p ∈ Icc (0:ℝ) 1) (h₀ : ∀ p ∈ strip 0 l, r ≤ ‖p.2‖ → χ p = 0) :
    (N.system.extend χ).Bounded l (1/2 * Λ ^ (-(5/2:ℝ))) (2 * Λ ^ (5/2:ℝ)) := by
  have hs := strip_slab l
  have hm : min (1/2 * Λ ^ (-(5/2:ℝ))) 1 = 1/2 * Λ ^ (-(5/2:ℝ)) := min_eq_left N.coercive_order.1
  have hM : max (2 * Λ ^ (5/2:ℝ)) 1 = 2 * Λ ^ (5/2:ℝ) := max_eq_left N.coercive_order.2
  have hr := System.extension (S := N.system) (χ := χ) h₁ (fun p hp => N.A₀_symm hp)
    (fun j p _ => N.A_symm j p) (fun p hp => N.coercive hp) fun p hp => N.speed_sqrt hp
  rw [hm,hM] at hr
  have s₀ : ContDiffOn ℝ ∞ (N.system.extend χ).A₀ (slab l) := by
    rw [← hs]
    exact (hχ.smul N.smooth_A₀).add ((contDiffOn_const.sub hχ).smul contDiffOn_const)
  have s₁ (j : Fin 3) : ContDiffOn ℝ ∞ ((N.system.extend χ).A j) (slab l) := by
    rw [← hs]
    exact hχ.smul (N.smooth_A j)
  have s₂ : ContDiffOn ℝ ∞ (N.system.extend χ).B (slab l) := by
    rw [← hs]
    exact hχ.smul N.smooth_B
  exact {
    time := N.lt
    positive := mul_pos (by norm_num) (Real.rpow_pos_of_pos N.pos _)
    order := N.coercive_order.1.trans N.coercive_order.2
    A₀_smooth := s₀
    A_smooth := s₁
    B_smooth := s₂
    A₀_bounded := bounded_of_constant N.lt s₀ ⟨1,fun p hp hx => (hr.2.2 p (h₀ p (hs ▸ hp) hx)).1⟩
    A_bounded := fun j => bounded_of_constant N.lt (s₁ j)
      ⟨0,fun p hp hx => (hr.2.2 p (h₀ p (hs ▸ hp) hx)).2.1 j⟩
    B_bounded := bounded_of_constant N.lt s₂
      ⟨0,fun p hp hx => (hr.2.2 p (h₀ p (hs ▸ hp) hx)).2.2⟩
    A₀_sym := fun p hp => (hr.1 p (hs ▸ hp)).1
    A_sym := fun j p hp => (hr.1 p (hs ▸ hp)).2.1 j
    coercive := fun p hp => (hr.1 p (hs ▸ hp)).2.2.1 }

/-- The speed of the interpolated system is at most `6Λ⁵`. -/
theorem extended_speed (h₁ : ∀ p ∈ strip 0 l, χ p ∈ Icc (0:ℝ) 1) :
    (N.system.extend χ).speed l (1/2 * Λ ^ (-(5/2:ℝ))) ≤ 6 * Λ ^ 5 := by
  have hΛ := N.pos
  have hs (j : Fin 3) : System.supremum l ((N.system.extend χ).A j) ≤ Λ ^ (5/2:ℝ) := by
    refine Real.sSup_le ?_ (Real.rpow_nonneg hΛ.le _)
    rintro _ ⟨p,hp,rfl⟩
    have hp' : p ∈ strip 0 l := by rwa [strip_slab]
    change ‖χ p • N.system.A j p‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (h₁ p hp').1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h₁ p hp').2).trans (N.flux_bound hp' j)
  have hp : Λ ^ (5/2:ℝ) * Λ ^ (5/2:ℝ) = Λ ^ 5 := by
    rw [← Real.rpow_add hΛ,← Real.rpow_natCast]
    norm_num
  have hi : (1/2 * Λ ^ (-(5/2:ℝ)))⁻¹ = 2 * Λ ^ (5/2:ℝ) := by
    rw [Real.rpow_neg hΛ.le,mul_inv,inv_inv]
    norm_num
  unfold System.speed
  rw [hi]
  calc 2 * Λ ^ (5/2:ℝ) * ∑ j, System.supremum l ((N.system.extend χ).A j) ≤
      2 * Λ ^ (5/2:ℝ) * ∑ _j : Fin 3, Λ ^ (5/2:ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hs j)
          (mul_nonneg zero_le_two (Real.rpow_nonneg hΛ.le _))
    _ = 6 * (Λ ^ (5/2:ℝ) * Λ ^ (5/2:ℝ)) := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      ring
    _ = 6 * Λ ^ 5 := by rw [hp]

/-- A solution of the interpolated system solves the original one, if the solution and the source
vanish on an open set W outside of which the cutoff is 1. -/
theorem solves_of_extended {U G : Point 3 → Eucl 5} {W : Set (Point 3)} (hW : IsOpen W)
    (h : (N.system.extend χ).Solves l (slab l) U G) (h₁ : ∀ p ∈ strip 0 l, p ∉ W → χ p = 1)
    (hU : ∀ p ∈ part 0 l W, U p = 0) (hG : ∀ p ∈ part 0 l W, G p = 0) : N.Solves univ U G := by
  intro p hp
  have hp' : p ∈ slab l := by rw [← strip_slab]; exact hp.1
  by_cases hx : p ∈ W
  · have hpW : p ∈ part 0 l W := ⟨hp.1,hx⟩
    have hz : EqOn U (fun _ => 0) (part 0 l W) := hU
    have e₁ : timeD 0 l U p = 0 := (timeD_congr hW hpW hz).trans
      (congrFun (derivWithin_const (Icc 0 l) (0 : Eucl 5)) p.1)
    have e₂ (j : Fin 3) : dx U j p = 0 := (dx_congr hW hpW hz j).trans (deriv_const _ _)
    simp only [e₁,e₂,hU p hpW,hG p hpW,map_zero,Finset.sum_const_zero,add_zero]
  · have hs := h p hp'
    obtain ⟨e₀,e₁,e₂⟩ := (System.extension (S := N.system) (χ := χ) (D := ∅) (lam := 0) (Λ := 0)
      (v := 0) (fun _ h => h.elim) (fun _ h => h.elim) (fun _ _ h => h.elim) (fun _ h => h.elim)
      fun _ h => h.elim).2.1 p (h₁ p hp.1 hx)
    simp only [e₀,e₁,e₂] at hs
    exact hs

variable {R₀ : ℝ}

/-- The real version of `st:fd160-1:compact-one-side`. -/
theorem one_side_real (hR : 0 < R₀) {v w : Eucl 3 → ℝ} (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w)
    {F : Point 3 → ℝ} (hF : ContDiffOn ℝ ∞ F (strip 0 l)) (hv₀ : ∀ x, R₀ ≤ ‖x‖ → v x = 0)
    (hw₀ : ∀ x, R₀ ≤ ‖x‖ → w x = 0) (hF₀ : ∀ t ∈ Icc 0 l, ∀ x, R₀ ≤ ‖x‖ → F (t,x) = 0) :
    ∃ u : Point 3 → ℝ, ContDiffOn ℝ ∞ u (strip 0 l) ∧ (∀ p ∈ strip 0 l, N.wave u p = F p) ∧
      (∀ x, u (0,x) = v x) ∧ (∀ x, timeD 0 l u (0,x) = N.n (0,x) * w x) ∧
      ∀ t ∈ Icc 0 l, ∀ x, R₀ + 6 * Λ ^ 5 * l + 1 ≤ ‖x‖ → u (t,x) = 0 := by
  have hl := N.lt
  have h0 : (0:ℝ) ∈ Icc 0 l := left_mem_Icc.mpr hl.le
  obtain ⟨c,hc,hcs,hc₁,hcK,-⟩ := smooth_compact_cutoff (E := Eucl 3) isOpen_univ
    (isCompact_closedBall 0 (R₀ + 6 * Λ ^ 5 * l + 2)) (subset_univ _)
  obtain ⟨r,hr⟩ := hcs.isCompact.isBounded.subset_closedBall 0
  have hχ : ContDiffOn ℝ ∞ (fun p : Point 3 => c p.2) (strip 0 l) :=
    (hc.comp contDiff_snd).contDiffOn
  have hb := N.extended_bounded (χ := fun p => c p.2) (r := r + 1) hχ (fun p _ => hc₁ p.2)
    fun p _ hx => image_eq_zero_of_notMem_tsupport fun hm => by
      have := hr hm
      rw [mem_closedBall_zero_iff] at this
      linarith
  let a : Eucl 3 → Eucl 5 := fun x => WithLp.toLp 2 fun i => Fin.cases (v x)
    (fun i => Fin.cases (N.n (0,x) * w x)
      (fun j => fderiv ℝ v x (EuclideanSpace.single j 1)) i) i
  have hn : ContDiff ℝ ∞ fun x : Eucl 3 => N.n (0,x) :=
    contDiffOn_univ.mp (N.smooth_n.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun x _ => ⟨h0,mem_univ _⟩)
  have ha : ContDiff ℝ ∞ a := by
    refine contDiff_euclidean.mpr fun i => ?_
    refine Fin.cases hv (fun i => Fin.cases (hn.mul hw) (fun j => ?_) i) i
    exact (hv.fderiv_right (by simp)).clm_apply contDiff_const
  have ha₀ : ∀ x, R₀ ≤ ‖x‖ → a x = 0 := by
    intro x hx
    ext i
    refine Fin.cases (hv₀ x hx) (fun i => Fin.cases ?_ (fun j => ?_) i) i
    · change N.n (0,x) * w x = 0
      rw [hw₀ x hx,mul_zero]
    · change fderiv ℝ v x (EuclideanSpace.single j 1) = 0
      rw [partial_zero hv hR hv₀ x hx]
      rfl
  have hG : ContDiffOn ℝ ∞ (N.forceOf F) (slab l) := by
    rw [← strip_slab]
    have h := N.smooth_forceOf (W := univ) (F := F) (hF.mono inter_subset_left)
    exact h.mono fun p hp => ⟨hp,mem_univ _⟩
  have hG₀ : ∀ t ∈ Icc 0 l, ∀ x, R₀ ≤ ‖x‖ → N.forceOf F (t,x) = 0 := by
    intro t ht x hx
    ext i
    refine Fin.cases rfl (fun i => Fin.cases ?_ (fun _ => rfl) i) i
    change -(N.ρ (t,x) * F (t,x)) = 0
    rw [hF₀ t ht x hx,mul_zero,neg_zero]
  obtain ⟨U,hU,hS,hi,hz,-⟩ := hb.euclidean_smooth ha hG ha₀ hG₀
  have hv' := N.extended_speed (χ := fun p => c p.2) fun p _ => hc₁ p.2
  have hz' : ∀ t ∈ Icc 0 l, ∀ x, R₀ + 6 * Λ ^ 5 * l + 1 ≤ ‖x‖ → U (t,x) = 0 := by
    refine fun t ht x hx => hz t ht x (le_trans ?_ hx)
    gcongr
  have hp : 0 ≤ 6 * Λ ^ 5 * l := by
    have := N.pos
    positivity
  have hs := N.solves_of_extended (W := {p | R₀ + 6 * Λ ^ 5 * l + 1 < ‖p.2‖})
    (isOpen_lt continuous_const continuous_snd.norm) hS (fun p _ hx => hcK (by
      rw [mem_closedBall_zero_iff]
      have : ‖p.2‖ ≤ R₀ + 6 * Λ ^ 5 * l + 1 := not_lt.mp hx
      linarith)) (fun p hp => hz' p.1 hp.1.1 p.2 (le_of_lt hp.2))
    fun p hp => hG₀ p.1 hp.1.1 p.2 (by linarith [show _ < ‖p.2‖ from hp.2])
  have hU' : ContDiffOn ℝ ∞ U (part 0 l univ) := hU.mono fun p hp => hp.1.1
  have hpart : ∀ p, p ∈ strip 0 l → p ∈ part 0 l (univ : Set (Point 3)) :=
    fun p hp => ⟨hp,mem_univ _⟩
  have hv0 : ∀ x : Eucl 3, U (0,x) 0 = v x := fun x => by rw [hi]; rfl
  obtain ⟨h₁,h₂⟩ := N.wave_of_system isOpen_univ hU' hs fun p hp => ⟨Icc 0 l,ordConnected_Icc,
    hp.1.1,fun t ht => ⟨⟨ht,mem_univ _⟩,mem_univ _⟩,0,h0,fun k => by
      rw [hi]
      have hd : dx (fun q => U q 0) k (0,p.2) =
          deriv (fun s : ℝ => v (p.2 + s • EuclideanSpace.single k 1)) 0 := by
        unfold dx
        simp only [hv0]
      rw [hd]
      have hf := (hv.differentiable (by simp) p.2).hasFDerivAt.hasLineDerivAt
        (EuclideanSpace.single k 1)
      exact hf.deriv.symm⟩
  refine ⟨fun q => U q 0,?_,fun p hp => h₂ p (hpart p hp),hv0,fun x => ?_,fun t ht x hx => ?_⟩
  · rw [strip_slab]
    exact (EuclideanSpace.proj (0 : Fin 5) : Eucl 5 →L[ℝ] ℝ).contDiff.comp_contDiffOn hU
  · have h := congrArg (fun z : Eucl 5 => z 1) (h₁ (0,x) (hpart _ ⟨h0,mem_univ _⟩))
    exact h.symm.trans (congrArg (fun z : Eucl 5 => z 1) (hi x))
  · change U (t,x) 0 = 0
    rw [hz' t ht x hx]
    rfl

/-- The function with given real and imaginary parts, with the operator on both parts. -/
theorem wave_parts {a b : ℝ} (N : NormalMetric a b Λ) {W : Set (Point 3)} (hW : IsOpen W)
    {u : Point 3 → ℂ} (hu : ContDiffOn ℝ ∞ u (part a b W)) {p : Point 3} (hp : p ∈ part a b W) :
    N.wave u p = ⟨N.wave (fun q => (u q).re) p,N.wave (fun q => (u q).im) p⟩ :=
  Complex.ext (N.wave_clm hW hu hp Complex.reCLM).symm (N.wave_clm hW hu hp Complex.imCLM).symm

theorem smooth_complex {s : Set (Point 3)} {u₁ u₂ : Point 3 → ℝ} (h₁ : ContDiffOn ℝ ∞ u₁ s)
    (h₂ : ContDiffOn ℝ ∞ u₂ s) : ContDiffOn ℝ ∞ (fun p => (⟨u₁ p,u₂ p⟩ : ℂ)) s :=
  Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn (h₁.prodMk h₂)

/-- Lemma `st:fd160-1:compact-one-side`. The support is in the closed ball of radius
`R₀ + 6Λ⁵l + 1`. -/
theorem compact_one_side (hR : 0 < R₀) {v w : Eucl 3 → ℂ} (hv : ContDiff ℝ ∞ v)
    (hw : ContDiff ℝ ∞ w) {F : Point 3 → ℂ} (hF : ContDiffOn ℝ ∞ F (strip 0 l))
    (hv₀ : ∀ x, R₀ ≤ ‖x‖ → v x = 0) (hw₀ : ∀ x, R₀ ≤ ‖x‖ → w x = 0)
    (hF₀ : ∀ t ∈ Icc 0 l, ∀ x, R₀ ≤ ‖x‖ → F (t,x) = 0) :
    ∃ u : Point 3 → ℂ, ContDiffOn ℝ ∞ u (strip 0 l) ∧ (∀ p ∈ strip 0 l, N.wave u p = F p) ∧
      (∀ x, u (0,x) = v x) ∧ (∀ x, (N.n (0,x))⁻¹ • timeD 0 l u (0,x) = w x) ∧
      ∀ t ∈ Icc 0 l, ∀ x, R₀ + 6 * Λ ^ 5 * l + 1 ≤ ‖x‖ → u (t,x) = 0 := by
  obtain ⟨u₁,s₁,e₁,v₁,w₁,z₁⟩ := N.one_side_real hR (Complex.reCLM.contDiff.comp hv)
    (Complex.reCLM.contDiff.comp hw) (Complex.reCLM.contDiff.comp_contDiffOn hF)
    (fun x hx => by simp [hv₀ x hx]) (fun x hx => by simp [hw₀ x hx])
    fun t ht x hx => by simp [hF₀ t ht x hx]
  obtain ⟨u₂,s₂,e₂,v₂,w₂,z₂⟩ := N.one_side_real hR (Complex.imCLM.contDiff.comp hv)
    (Complex.imCLM.contDiff.comp hw) (Complex.imCLM.contDiff.comp_contDiffOn hF)
    (fun x hx => by simp [hv₀ x hx]) (fun x hx => by simp [hw₀ x hx])
    fun t ht x hx => by simp [hF₀ t ht x hx]
  have hu := smooth_complex s₁ s₂
  have hu' : ContDiffOn ℝ ∞ (fun p => (⟨u₁ p,u₂ p⟩ : ℂ)) (part 0 l univ) :=
    hu.mono inter_subset_left
  have hpart : ∀ p, p ∈ strip 0 l → p ∈ part 0 l (univ : Set (Point 3)) :=
    fun p hp => ⟨hp,mem_univ _⟩
  refine ⟨fun p => ⟨u₁ p,u₂ p⟩,hu,fun p hp => ?_,fun x => Complex.ext (v₁ x) (v₂ x),fun x => ?_,
    fun t ht x hx => Complex.ext (z₁ t ht x hx) (z₂ t ht x hx)⟩
  · rw [N.wave_parts isOpen_univ hu' (hpart p hp)]
    exact Complex.ext (e₁ p hp) (e₂ p hp)
  · have hp : ((0,x) : Point 3) ∈ strip 0 l := ⟨left_mem_Icc.mpr N.lt.le,mem_univ _⟩
    have hd := hu'.differentiableOn (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have h₁ := timeD_clm N.lt isOpen_univ (hpart _ hp) hd Complex.reCLM
    have h₂ := timeD_clm N.lt isOpen_univ (hpart _ hp) hd Complex.imCLM
    rw [inv_smul_eq_iff₀ (N.n_pos hp).ne']
    refine Complex.ext (h₁.symm.trans ((w₁ x).trans ?_)) (h₂.symm.trans ((w₂ x).trans ?_)) <;> simp

end NormalMetric
end Curvature.Wave.Normal
