import Curvature.Wave.Normal.Constraint

/-!
# The classical normal wave operator up to the caps

For `st:fd160-1:compact-one-side` and the lemmas after it. The operator
`□u = ρ⁻¹(∂_i(h^{ij}∂_ju) - ∂_t(μ∂_tu))` uses the time derivative within the interval, so it is
defined on relatively open parts of the closed strip. It commutes with linear maps of the values,
and a real function u solves `□u = F` exactly when `(u,∂_tu,D_xu)` solves the first-order system
with source `(0,-ρF,0)`.
-/

open Filter Matrix Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Wave.Normal

section Partials

variable {d : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {a b : ℝ} {f g : Point d → E} {W : Set (Point d)} {p : Point d}

theorem timeD_congr (hW : IsOpen W) (hp : p ∈ part a b W) (h : EqOn f g (part a b W)) :
    timeD a b f p = timeD a b g p := by
  have hV : (fun s : ℝ => (s,p.2)) ⁻¹' W ∈ 𝓝 p.1 :=
    (hW.preimage (by fun_prop)).mem_nhds hp.2
  refine EventuallyEq.derivWithin_eq ?_ (h hp)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hV,self_mem_nhdsWithin] with s hs hs' using
    h ⟨⟨hs',mem_univ _⟩,hs⟩

theorem dx_congr (hW : IsOpen W) (hp : p ∈ part a b W) (h : EqOn f g (part a b W)) (i : Fin d) :
    dx f i p = dx g i p := by
  have hV : (fun s : ℝ => (p.1,p.2 + s • (EuclideanSpace.single i 1 : Eucl d))) ⁻¹' W ∈
      𝓝 (0:ℝ) := (hW.preimage (by fun_prop)).mem_nhds (by simpa using hp.2)
  refine EventuallyEq.deriv_eq ?_
  filter_upwards [hV] with s hs using h ⟨⟨hp.1.1,mem_univ _⟩,hs⟩

section Rules

variable (hab : a < b) (hW : IsOpen W) (hf : DifferentiableOn ℝ f (part a b W))
  (hg : DifferentiableOn ℝ g (part a b W)) (hp : p ∈ part a b W)
include hW hp

theorem dx_clm (hf : DifferentiableOn ℝ f (part a b W)) (L : E →L[ℝ] F) (i : Fin d) :
    dx (fun q => L (f q)) i p = L (dx f i p) :=
  (L.hasFDerivAt.comp_hasDerivAt 0 (dx_has hW hf hp i)).deriv

theorem dx_smul {c : Point d → ℝ} (hc : DifferentiableOn ℝ c (part a b W))
    (hf : DifferentiableOn ℝ f (part a b W)) (i : Fin d) :
    dx (fun q => c q • f q) i p = c p • dx f i p + dx c i p • f p := by
  have h : HasDerivAt (fun s : ℝ => c (p.1,p.2 + s • EuclideanSpace.single i 1) •
      f (p.1,p.2 + s • EuclideanSpace.single i 1)) _ 0 :=
    (dx_has hW hc hp i).smul (dx_has hW hf hp i)
  refine h.deriv.trans ?_
  simp

theorem dx_sum {ι : Type*} (s : Finset ι) {f : ι → Point d → E}
    (hf : ∀ j ∈ s, DifferentiableOn ℝ (f j) (part a b W)) (i : Fin d) :
    dx (fun q => ∑ j ∈ s, f j q) i p = ∑ j ∈ s, dx (f j) i p :=
  (HasDerivAt.fun_sum fun j hj => dx_has hW (hf j hj) hp i).deriv

include hab

theorem timeD_clm (hf : DifferentiableOn ℝ f (part a b W)) (L : E →L[ℝ] F) :
    timeD a b (fun q => L (f q)) p = L (timeD a b f p) :=
  (L.hasFDerivAt.comp_hasDerivWithinAt p.1 (timeD_has hW hf hp)).derivWithin
    (uniqueDiffOn_Icc hab _ hp.1.1)

theorem timeD_smul {c : Point d → ℝ} (hc : DifferentiableOn ℝ c (part a b W))
    (hf : DifferentiableOn ℝ f (part a b W)) :
    timeD a b (fun q => c q • f q) p = c p • timeD a b f p + timeD a b c p • f p :=
  ((timeD_has hW hc hp).smul (timeD_has hW hf hp)).derivWithin (uniqueDiffOn_Icc hab _ hp.1.1)

include hf hg

theorem timeD_sub : timeD a b (fun q => f q - g q) p = timeD a b f p - timeD a b g p :=
  ((timeD_has hW hf hp).sub (timeD_has hW hg hp)).derivWithin (uniqueDiffOn_Icc hab _ hp.1.1)

omit hab in
theorem dx_sub' (i : Fin d) : dx (fun q => f q - g q) i p = dx f i p - dx g i p :=
  ((dx_has hW hf hp i).sub (dx_has hW hg hp i)).deriv

end Rules

end Partials

namespace NormalMetric

variable {a b Λ : ℝ} (N : NormalMetric a b Λ) {W : Set (Point 3)} {p : Point 3}
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {u v : Point 3 → E}

/-- The divergence `ρ□u = ∂_i(h^{ij}∂_ju) - ∂_t(μ∂_tu)`, with time derivatives within `[a,b]`. -/
def flow (u : Point 3 → E) (p : Point 3) : E :=
  (∑ i, dx (fun q => ∑ j, N.h q i j • dx u j q) i p) -
    timeD a b (fun q => N.μ q • timeD a b u q) p

/-- The classical wave operator, with time derivatives within `[a,b]`. -/
def wave (u : Point 3 → E) (p : Point 3) : E := (N.ρ p)⁻¹ • N.flow u p

omit [NormedSpace ℝ E] in
theorem part_strip (W : Set (Point 3)) : part a b W ⊆ strip a b := inter_subset_left

theorem ρ_wave (hp : p ∈ strip a b) (u : Point 3 → E) : N.ρ p • N.wave u p = N.flow u p := by
  rw [wave,smul_smul,mul_inv_cancel₀ (N.ρ_pos hp).ne',one_smul]

section Local

variable (hW : IsOpen W)
include hW

theorem flow_congr (h : EqOn u v (part a b W)) (hp : p ∈ part a b W) :
    N.flow u p = N.flow v p := by
  unfold flow
  congr 1
  · refine Finset.sum_congr rfl fun i _ => dx_congr hW hp (fun q hq => ?_) i
    exact Finset.sum_congr rfl fun j _ => by rw [dx_congr hW hq h j]
  · refine timeD_congr hW hp fun q hq => ?_
    rw [timeD_congr hW hq h]

theorem wave_congr (h : EqOn u v (part a b W)) (hp : p ∈ part a b W) :
    N.wave u p = N.wave v p := by rw [wave,wave,N.flow_congr hW h hp]

variable (hu : ContDiffOn ℝ ∞ u (part a b W)) (hv : ContDiffOn ℝ ∞ v (part a b W))
include hu

theorem smooth_flow : ContDiffOn ℝ ∞ (N.flow u) (part a b W) := by
  refine ContDiffOn.sub (ContDiffOn.sum fun i _ => smooth_dx N.lt hW (ContDiffOn.sum fun j _ =>
    ((N.smooth_h i j).mono inter_subset_left).smul (smooth_dx N.lt hW hu j)) i)
    (smooth_timeD N.lt hW ((N.smooth_μ.mono inter_subset_left).smul (smooth_timeD N.lt hW hu)))

theorem smooth_wave : ContDiffOn ℝ ∞ (N.wave u) (part a b W) :=
  ((N.smooth_ρ.mono inter_subset_left).inv fun _ hp => (N.ρ_pos hp.1).ne').smul
    (N.smooth_flow hW hu)

variable (hp : p ∈ part a b W)
include hp

/-- The expanded divergence. -/
theorem flow_expand : N.flow u p = ((∑ i, ∑ j, N.h p i j • dx (dx u j) i p) +
    ∑ j, N.divh j p • dx u j p) -
      (N.μ p • timeD a b (timeD a b u) p + timeD a b N.μ p • timeD a b u p) := by
  have hh (i j : Fin 3) : DifferentiableOn ℝ (fun q => N.h q i j) (part a b W) :=
    ((N.smooth_h i j).mono inter_subset_left).differentiableOn (by simp)
  have hd (j : Fin 3) : DifferentiableOn ℝ (dx u j) (part a b W) :=
    (smooth_dx N.lt hW hu j).differentiableOn (by simp)
  unfold flow
  rw [timeD_smul N.lt hW hp ((N.smooth_μ.mono inter_subset_left).differentiableOn (by simp))
    ((smooth_timeD N.lt hW hu).differentiableOn (by simp))]
  congr 1
  have he (i : Fin 3) : dx (fun q => ∑ j, N.h q i j • dx u j q) i p =
      (∑ j, N.h p i j • dx (dx u j) i p) + ∑ j, dx (fun q => N.h q i j) i p • dx u j p := by
    refine (dx_sum (f := fun j q => N.h q i j • dx u j q) hW hp Finset.univ
      (fun j _ => (hh i j).smul (hd j)) i).trans ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => dx_smul hW hp (hh i j) (hd j) i
  rw [Finset.sum_congr rfl fun i _ => he i,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => (Finset.sum_smul ..).symm

/-- Linear maps of the values commute with the operator. -/
theorem flow_clm (L : E →L[ℝ] F) : N.flow (fun q => L (u q)) p = L (N.flow u p) := by
  have hL : ContDiffOn ℝ ∞ (fun q => L (u q)) (part a b W) := L.contDiff.comp_contDiffOn hu
  have hd := hu.differentiableOn (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have h₁ (j : Fin 3) : EqOn (dx (fun q => L (u q)) j) (fun q => L (dx u j q)) (part a b W) :=
    fun q hq => dx_clm hW hq hd L j
  have h₂ : EqOn (timeD a b fun q => L (u q)) (fun q => L (timeD a b u q)) (part a b W) :=
    fun q hq => timeD_clm N.lt hW hq hd L
  rw [N.flow_expand hW hL hp,N.flow_expand hW hu hp,timeD_congr hW hp h₂,h₂ hp,
    timeD_clm N.lt hW hp ((smooth_timeD N.lt hW hu).differentiableOn (by simp)) L]
  simp only [map_sub,map_add,map_sum,map_smul]
  congr 2
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [dx_congr hW hp (h₁ j),dx_clm hW hp ((smooth_dx N.lt hW hu j).differentiableOn (by simp)) L]
  · exact Finset.sum_congr rfl fun j _ => by rw [h₁ j hp]

theorem wave_clm (L : E →L[ℝ] F) : N.wave (fun q => L (u q)) p = L (N.wave u p) := by
  rw [wave,wave,N.flow_clm hW hu hp L,map_smul]

include hv in
theorem flow_sub : N.flow (fun q => u q - v q) p = N.flow u p - N.flow v p := by
  have hd := hu.differentiableOn (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hd' := hv.differentiableOn (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have h₁ (j : Fin 3) : EqOn (dx (fun q => u q - v q) j) (fun q => dx u j q - dx v j q)
      (part a b W) := fun q hq => dx_sub' hW hd hd' hq j
  have h₂ : EqOn (timeD a b fun q => u q - v q) (fun q => timeD a b u q - timeD a b v q)
      (part a b W) := fun q hq => timeD_sub N.lt hW hd hd' hq
  rw [N.flow_expand hW (hu.sub hv) hp,N.flow_expand hW hu hp,N.flow_expand hW hv hp,
    timeD_congr hW hp h₂,h₂ hp,timeD_sub N.lt hW
      ((smooth_timeD N.lt hW hu).differentiableOn (by simp))
      ((smooth_timeD N.lt hW hv).differentiableOn (by simp)) hp]
  have e₁ (i j : Fin 3) :
      dx (dx (fun q => u q - v q) j) i p = dx (dx u j) i p - dx (dx v j) i p := by
    rw [dx_congr hW hp (h₁ j)]
    exact dx_sub' hW ((smooth_dx N.lt hW hu j).differentiableOn (by simp))
      ((smooth_dx N.lt hW hv j).differentiableOn (by simp)) hp i
  simp only [e₁,h₁ _ hp,smul_sub,Finset.sum_sub_distrib]
  abel

include hv in
theorem wave_sub : N.wave (fun q => u q - v q) p = N.wave u p - N.wave v p := by
  rw [wave,wave,wave,N.flow_sub hW hu hv hp,smul_sub]

end Local

section System

variable {U G : Point 3 → Eucl 5} (hW : IsOpen W)
include hW

/-- The three groups of rows of the first-order system. -/
theorem solves_rows (hU : ContDiffOn ℝ ∞ U (part a b W)) : N.Solves W U G ↔
    ∀ p ∈ part a b W, timeD a b (fun q => U q 0) p - U p 1 = G p 0 ∧
      (N.μ p * timeD a b (fun q => U q 1) p -
          ∑ j : Fin 3, ∑ k : Fin 3, N.h p j k * dx (fun q => U q k.succ.succ) j p) +
        (timeD a b N.μ p * U p 1 - ∑ k : Fin 3, N.divh k p * U p k.succ.succ) = G p 1 ∧
      ∀ i : Fin 3, (∑ k : Fin 3, N.h p i k * timeD a b (fun q => U q k.succ.succ) p) -
        (∑ j : Fin 3, N.h p j i * dx (fun q => U q 1) j p) = G p i.succ.succ := by
  refine forall₂_congr fun p hp => ?_
  have ht (i : Fin 5) := N.component_time hW hU hp i
  have hx (i : Fin 5) (k : Fin 3) := component_dx hW hU hp i k
  have hs (i : Fin 5) : (∑ j, N.system.A j p (dx U j p)) i =
      ∑ j, (flux (N.h p j) *ᵥ (dx U j p).ofLp) i := by
    rw [WithLp.ofLp_sum,Finset.sum_apply]
    rfl
  have he (i : Fin 5) : (N.system.A₀ p (timeD a b U p) + (∑ j, N.system.A j p (dx U j p)) +
      N.system.B p (U p)) i = (mass (N.μ p) (N.h p) *ᵥ (timeD a b U p).ofLp) i +
        (∑ j, (flux (N.h p j) *ᵥ (dx U j p).ofLp) i) +
        (low (timeD a b N.μ p) (fun j => N.divh j p) *ᵥ (U p).ofLp) i := by
    rw [← hs]
    rfl
  have r₀ : (N.system.A₀ p (timeD a b U p) + (∑ j, N.system.A j p (dx U j p)) +
      N.system.B p (U p)) 0 = timeD a b (fun q => U q 0) p - U p 1 := by
    rw [he,(mass_mulVec _ _ _).1,(low_mulVec _ _ _).1,
      Finset.sum_eq_zero fun j _ => (flux_mulVec (N.h p j) (dx U j p).ofLp).1,add_zero,ht]
    rfl
  have r₁ : (N.system.A₀ p (timeD a b U p) + (∑ j, N.system.A j p (dx U j p)) +
      N.system.B p (U p)) 1 = (N.μ p * timeD a b (fun q => U q 1) p -
          ∑ j : Fin 3, ∑ k : Fin 3, N.h p j k * dx (fun q => U q k.succ.succ) j p) +
        (timeD a b N.μ p * U p 1 - ∑ k : Fin 3, N.divh k p * U p k.succ.succ) := by
    rw [he,(mass_mulVec _ _ _).2.1,(low_mulVec _ _ _).2.1,
      Finset.sum_congr rfl fun j _ => (flux_mulVec (N.h p j) (dx U j p).ofLp).2.1,
      Finset.sum_neg_distrib,ht]
    simp only [hx]
    rfl
  have r₂ (i : Fin 3) : (N.system.A₀ p (timeD a b U p) + (∑ j, N.system.A j p (dx U j p)) +
      N.system.B p (U p)) i.succ.succ =
        (∑ k : Fin 3, N.h p i k * timeD a b (fun q => U q k.succ.succ) p) -
        (∑ j : Fin 3, N.h p j i * dx (fun q => U q 1) j p) := by
    rw [he,(mass_mulVec _ _ _).2.2 i,(low_mulVec _ _ _).2.2 i,
      Finset.sum_congr rfl fun j _ => (flux_mulVec (N.h p j) (dx U j p).ofLp).2.2 i,
      Finset.sum_neg_distrib,add_zero,← sub_eq_add_neg]
    simp only [hx,ht]
  constructor
  · intro h
    rw [← r₀,← r₁]
    simp only [← r₂,h]
    exact ⟨trivial,trivial,fun _ => trivial⟩
  · rintro ⟨h₀,h₁,h₂⟩
    ext i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
    · exact r₀.trans h₀
    · exact r₁.trans h₁
    · exact (r₂ i).trans (h₂ i)

/-- The first-order vector `(u,∂_tu,D_xu)` of a real function. -/
def stateOf (a b : ℝ) (u : Point 3 → ℝ) (p : Point 3) : Eucl 5 :=
  WithLp.toLp 2 fun i => Fin.cases (u p) (fun i => Fin.cases (timeD a b u p)
    (fun j => dx u j p) i) i

/-- The source vector `(0,-ρF,0)`. -/
def forceOf (F : Point 3 → ℝ) (p : Point 3) : Eucl 5 :=
  WithLp.toLp 2 fun i => Fin.cases 0 (fun i => Fin.cases (-(N.ρ p * F p)) (fun _ => 0) i) i

omit hW in
theorem smooth_forceOf {F : Point 3 → ℝ} (hF : ContDiffOn ℝ ∞ F (part a b W)) :
    ContDiffOn ℝ ∞ (N.forceOf F) (part a b W) := by
  refine contDiffOn_euclidean.mpr fun i => ?_
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
  · exact contDiffOn_const
  · exact ((N.smooth_ρ.mono inter_subset_left).mul hF).neg
  · exact contDiffOn_const

include N in
theorem smooth_stateOf {u : Point 3 → ℝ} (hu : ContDiffOn ℝ ∞ u (part a b W)) :
    ContDiffOn ℝ ∞ (stateOf a b u) (part a b W) := by
  refine contDiffOn_euclidean.mpr fun i => ?_
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
  · exact hu
  · exact smooth_timeD N.lt hW hu
  · exact smooth_dx N.lt hW hu _

/-- The row of P in the first-order system is the wave equation. -/
theorem row_wave {u : Point 3 → ℝ} (hu : ContDiffOn ℝ ∞ u (part a b W)) (hp : p ∈ part a b W) :
    (N.μ p * timeD a b (timeD a b u) p - ∑ j : Fin 3, ∑ k : Fin 3, N.h p j k * dx (dx u k) j p) +
      (timeD a b N.μ p * timeD a b u p - ∑ k : Fin 3, N.divh k p * dx u k p) =
        -(N.ρ p * N.wave u p) := by
  have h := N.ρ_wave hp.1 u
  rw [N.flow_expand hW hu hp] at h
  simp only [smul_eq_mul] at h
  rw [h]
  ring

theorem solves_state {u F : Point 3 → ℝ} (hu : ContDiffOn ℝ ∞ u (part a b W)) :
    N.Solves W (stateOf a b u) (N.forceOf F) ↔ ∀ p ∈ part a b W, N.wave u p = F p := by
  rw [N.solves_rows hW (N.smooth_stateOf hW hu)]
  refine forall₂_congr fun p hp => ?_
  have hr := N.row_wave hW hu hp
  constructor
  · intro h
    have h₁ : _ = -(N.ρ p * F p) := h.2.1
    exact mul_left_cancel₀ (N.ρ_pos hp.1).ne' (neg_injective (hr.symm.trans h₁))
  · intro h
    refine ⟨sub_self _,?_,fun i => ?_⟩
    · rw [h] at hr
      exact hr
    · change (∑ k : Fin 3, N.h p i k * timeD a b (dx u k) p) -
        (∑ j : Fin 3, N.h p j i * dx (timeD a b u) j p) = 0
      refine sub_eq_zero.mpr (Finset.sum_congr rfl fun k _ => ?_)
      rw [timeD_dx N.lt hW hu hp k,(N.h_symm hp.1).apply i k]

/-- A smooth solution of the system with source `(0,-ρF,0)`, whose components `Q` are the spatial
derivatives of u at one time of each vertical interval, is the vector of u, and `□u = F`. -/
theorem wave_of_system (hU : ContDiffOn ℝ ∞ U (part a b W)) {F : Point 3 → ℝ}
    (h : N.Solves W U (N.forceOf F))
    (hx : ∀ p ∈ part a b W, ∃ I : Set ℝ, I.OrdConnected ∧ p.1 ∈ I ∧
      (∀ t ∈ I, (t,p.2) ∈ part a b W) ∧ ∃ s ∈ I, ∀ k : Fin 3,
        U (s,p.2) k.succ.succ = dx (fun q => U q 0) k (s,p.2)) :
    (∀ p ∈ part a b W, U p = stateOf a b (fun q => U q 0) p) ∧
      ∀ p ∈ part a b W, N.wave (fun q => U q 0) p = F p := by
  obtain ⟨h₁,h₂⟩ := N.constraint hW hU h (fun _ _ => rfl) fun _ _ _ => rfl
  have he : ∀ p ∈ part a b W, U p = stateOf a b (fun q => U q 0) p := by
    intro p hp
    ext i
    refine Fin.cases rfl (fun i => Fin.cases (h₁ p hp) (fun k => ?_) i) i
    obtain ⟨I,hI,hpI,hm,s,hs,hk⟩ := hx p hp
    have hc := h₂ p.2 I hI hm s hs p.1 hpI k
    rw [hk k,sub_self] at hc
    exact sub_eq_zero.mp hc.symm
  have hu : ContDiffOn ℝ ∞ (fun q => U q 0) (part a b W) :=
    (EuclideanSpace.proj (0 : Fin 5) : Eucl 5 →L[ℝ] ℝ).contDiff.comp_contDiffOn hU
  refine ⟨he,(N.solves_state hW hu).mp ?_⟩
  intro p hp
  have hd : timeD a b (stateOf a b fun q => U q 0) p = timeD a b U p :=
    timeD_congr hW hp fun q hq => (he q hq).symm
  have hd' (j : Fin 3) : dx (stateOf a b fun q => U q 0) j p = dx U j p :=
    dx_congr hW hp (fun q hq => (he q hq).symm) j
  rw [hd,← he p hp]
  simp only [hd']
  exact h p hp

end System
end NormalMetric
end Curvature.Wave.Normal
