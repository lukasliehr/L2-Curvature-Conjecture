import Curvature.Optical.Flow.Maximal
import Curvature.Optical.Initial
import Curvature.Geometry.LocalInverse

/-!
# Joint regularity of maximal flow

Lemma 29.16, `st:optical:maximal-flow`, part06.tex lines 3755–3801.
Near any pair of times the compact-interval family gives local coordinates
with a fixed initial time. Inverting the initial-data block then permits
the initial time itself to vary.
-/

open Filter Set Curvature.Parabolic
open scoped Topology ContDiff

noncomputable section

namespace Curvature.Optical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {U : Set (ℝ × E)} {V : ℝ × E → E} {k ℓ : ℕ∞} {a : E} {s t : ℝ}

private theorem compact_time_window {I : Set ℝ} (ho : IsOpen I) (hc : I.OrdConnected)
    (hs : s ∈ I) (ht : t ∈ I) :
    ∃ l r, s ∈ Ioo l r ∧ t ∈ Ioo l r ∧ Icc l r ⊆ I := by
  obtain ⟨l, r₁, hs', h₁, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds (ho.mem_nhds hs)
  obtain ⟨l₂, r, ht', h₂, hsub'⟩ := exists_Icc_mem_subset_of_mem_nhds (ho.mem_nhds ht)
  rw [← mem_interior_iff_mem_nhds, interior_Icc] at h₁ h₂
  have hl := hsub (left_mem_Icc.mpr (hs'.1.trans hs'.2))
  have hr₁ := hsub (right_mem_Icc.mpr (hs'.1.trans hs'.2))
  have hl₂ := hsub' (left_mem_Icc.mpr (ht'.1.trans ht'.2))
  have hr := hsub' (right_mem_Icc.mpr (ht'.1.trans ht'.2))
  refine ⟨min l l₂, max r₁ r, ⟨lt_of_le_of_lt (min_le_left _ _) h₁.1,
    lt_of_lt_of_le h₁.2 (le_max_left _ _)⟩, ⟨lt_of_le_of_lt (min_le_right _ _) h₂.1,
    lt_of_lt_of_le h₂.2 (le_max_right _ _)⟩, hc.out ?_ ?_⟩
  · rcases min_choice l l₂ with e | e <;> rwa [e]
  · rcases max_choice r₁ r with e | e <;> rwa [e]

/-- A map preserving time and fixing one spatial slice has injective
derivative there. Differentiate the two exact identities on that slice. -/
private theorem derivative_injective {G : ℝ × E → ℝ × E}
    (hd : DifferentiableAt ℝ G (s, a)) (htime : ∀ p, (G p).1 = p.1)
    (hfix : ∀ᶠ x in 𝓝 a, G (s, x) = (s, x)) :
    Function.Injective (fderiv ℝ G (s, a)) := by
  let L := fderiv ℝ G (s, a)
  have he₁ : (ContinuousLinearMap.fst ℝ ℝ E).comp L = ContinuousLinearMap.fst ℝ ℝ E :=
    hd.hasFDerivAt.fst.unique
      (hasFDerivAt_fst.congr_of_eventuallyEq (.of_forall htime))
  have hi := hasFDerivAt_prodMk_right (𝕜 := ℝ) s a
  have he₂ : L.comp (ContinuousLinearMap.inr ℝ ℝ E) = ContinuousLinearMap.inr ℝ ℝ E :=
    (hd.hasFDerivAt.comp a hi).unique (hi.congr_of_eventuallyEq hfix)
  intro x y he
  have hxy : x.1 = y.1 := by
    change ContinuousLinearMap.fst ℝ ℝ E x = ContinuousLinearMap.fst ℝ ℝ E y
    rw [← he₁]
    exact congrArg Prod.fst he
  have hdif : L (x - y) = 0 := (map_sub L x y).trans (sub_eq_zero.mpr he)
  have eq : ContinuousLinearMap.inr ℝ ℝ E (x.2 - y.2) = x - y :=
    Prod.ext (sub_eq_zero.mpr hxy).symm rfl
  have he' : L (x - y) = x - y := by
    rw [← eq]
    exact DFunLike.congr_fun he₂ _
  exact sub_eq_zero.mp (he'.symm.trans hdif)

variable [FiniteDimensional ℝ E] (hU : IsOpen U) (hv : SpatialRegular k U V) (hk : 1 ≤ k)

include hU hv hk

/-- A compact interval containing both times in its interior, also when
they coincide or the final time is smaller than the initial time. -/
theorem local_initial_family (ht : t ∈ flowTime U V s a) :
    ∃ (l r : ℝ) (hs : s ∈ Ioo l r) (W : Set E) (z : ℝ × E → E),
      t ∈ Ioo l r ∧ IsOpen W ∧ a ∈ W ∧
      InitialFamily k U V (⟨s, Ioo_subset_Icc_self hs⟩ : Icc l r) W z := by
  obtain ⟨hs, he⟩ := flow_initial hU hv hk (initial_mem ht)
  obtain ⟨l, r, hs', ht', hsub⟩ := compact_time_window
    (isOpen_flowTime hU hv hk s a) (flowTime_interval _ _ _ _) hs ht
  let t₀ : Icc l r := ⟨s, Ioo_subset_Icc_self hs'⟩
  obtain ⟨W, z, hW, ha, _, hz⟩ := initial_derivatives (hs'.1.trans hs'.2) t₀ hU hv hk
    ((flow_solution hU hv hk (initial_mem ht)).restrict hsub ⟨s, t₀.2⟩ ordConnected_Icc)
  exact ⟨l, r, hs', W, z, ht', hW, he ▸ ha, hz⟩

private theorem local_flow_coordinates (hℓ : ContDiffOn ℝ ℓ V U)
    (ht : t ∈ flowTime U V s a) :
    ∃ O, IsOpen O ∧ (t, s, a) ∈ O ∧ O ⊆ flowDomain U V ∧
      ContDiffOn ℝ (min k (ℓ + 1)) (flow U V) O := by
  obtain ⟨l, r, hs, W, z, ht', hW, ha, hz⟩ := local_initial_family hU hv hk ht
  let G : ℝ × E → ℝ × E := fun p => (p.1, z p)
  let A := Ioo l r ×ˢ W
  have hA : IsOpen A := isOpen_Ioo.prod hW
  have hsa : (s, a) ∈ A := ⟨hs, ha⟩
  have hc := hz.joint ℓ hℓ
  have hG : ContDiffOn ℝ (min k (ℓ + 1)) G A := contDiffOn_fst.prodMk hc
  have hr : 1 ≤ min (k : ℕ∞ω) (ℓ + 1) :=
    le_min (by exact_mod_cast hk) le_add_self
  have hfix : ∀ᶠ x in 𝓝 a, G (s, x) = (s, x) :=
    (hW.eventually_mem ha).mono fun x hx => Prod.ext rfl (hz.initial x hx)
  obtain ⟨e, he, he₀, hes, _, hei⟩ := smoothLocalInverse_of_injective hA hsa hG hr
    (derivative_injective (hG.contDiffAt (hA.mem_nhds hsa) |>.differentiableAt (zero_lt_one.trans_le hr).ne')
      (fun _ => rfl) hfix)
  have htarget := e.map_source he₀
  rw [he, hfix.self_of_nhds] at htarget
  let O := Ioo l r ×ˢ e.target
  let P : ℝ × ℝ × E → ℝ × E := fun p => (p.1, (e.symm p.2).2)
  have hP : ContDiffOn ℝ (min k (ℓ + 1)) P O :=
    contDiffOn_fst.prodMk (hei.comp contDiffOn_snd fun _ hp => hp.2).snd
  have hmem : MapsTo P O A := fun _ hp => ⟨hp.1, (hes (e.map_target hp.2)).2⟩
  have heq (p : ℝ × ℝ × E) (hp : p ∈ O) :
      p ∈ flowDomain U V ∧ flow U V p = z (P p) := by
    have hu := hz.solution _ (hmem hp).2
    have hright := e.right_inv hp.2
    rw [he] at hright
    have htime : (e.symm p.2).1 = p.2.1 := by
      have h := congrArg Prod.fst hright
      exact h
    have hinit : z (p.2.1, (e.symm p.2).2) = p.2.2 := by
      have h := congrArg Prod.snd hright
      change z ((e.symm p.2).1, (e.symm p.2).2) = p.2.2 at h
      rwa [htime] at h
    have hs' : p.2.1 ∈ Icc l r := htime ▸ Ioo_subset_Icc_self (hes (e.map_target hp.2)).1
    have ht'' := Ioo_subset_Icc_self hp.1
    exact ⟨hu.subset_flowTime hs' hinit ht'', hu.flow_eq hU hv hk hs' hinit ht''⟩
  exact ⟨O, isOpen_Ioo.prod e.open_target, ⟨ht', htarget⟩, fun p hp => (heq p hp).1,
    (hc.comp hP hmem).congr fun p hp => (heq p hp).2⟩

theorem isOpen_flowDomain : IsOpen (flowDomain U V) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro ⟨t, s, a⟩ ht
  obtain ⟨O, hO, hm, hs, _⟩ := local_flow_coordinates hU hv hk
    (ℓ := 0) (by simpa using hv.cont) (s := s) (a := a) (t := t) ht
  exact mem_of_superset (hO.mem_nhds hm) hs

theorem contDiffOn_flow (hℓ : ContDiffOn ℝ ℓ V U) :
    ContDiffOn ℝ (min k (ℓ + 1)) (flow U V) (flowDomain U V) := by
  refine (isOpen_flowDomain hU hv hk).contDiffOn_iff.mpr ?_
  rintro ⟨t, s, a⟩ ht
  obtain ⟨O, hO, hm, _, hc⟩ := local_flow_coordinates hU hv hk hℓ
    (s := s) (a := a) (t := t) ht
  exact hc.contDiffAt (hO.mem_nhds hm)

theorem flow_joint_C1 : ContDiffOn ℝ 1 (flow U V) (flowDomain U V) := by
  have hk' : (1 : ℕ∞ω) ≤ k := by exact_mod_cast hk
  simpa [min_eq_right hk'] using
    contDiffOn_flow hU hv hk (ℓ := 0) (by simpa using hv.cont)

end Curvature.Optical
