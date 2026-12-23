import Curvature.ProductSlab.CapSeries.Series

/-!
# Signed labels of subintervals

For Lemma `st:fd161-2:cap-series`. On a closed subinterval `[c,d]` of I the initial coefficient is
`h_in + ∫_{[a,c)} h_s ds` and the later coefficients are the same. By the triangle inequality the
budget does not increase. The completed wave from the state at c and the restricted source is the
restriction of the wave. An interval of positive length has a closure `[c,d]` with `c < d`, and
differs from it by a null set.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Real Topology

noncomputable section

namespace Curvature.ProductSlab.FixedPhase

open Impulse (Slab)

section Budget

variable {S Λ : ℝ} {G : Slab S Λ} {η : Ioc (0:ℝ) 1} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] [SeparableSpace X] (D : Impulse.Data G η X) {k₀ : X}
    {k k' : ℝ → X}

theorem capBudget_integral {μ : Measure ℝ} (hk : Integrable k μ) :
    capBudget D (∫ s, k s ∂μ) ≤ ∫ s, capBudget D (k s) ∂μ := by
  unfold capBudget
  rw [integral_finsetSum _ fun σ _ => ((pairedInput D σ).integrable_comp hk).norm]
  refine Finset.sum_le_sum fun σ _ => ?_
  rw [← (pairedInput D σ).integral_comp_comm hk]
  exact norm_integral_le_integral_norm _

/-- The budget on a closed subinterval, with the earlier births in the initial coefficient. -/
theorem capFamily_restrict {I V : Window S} (hV : Icc V.a V.b ⊆ Icc I.a I.b)
    (hk : Integrable k (stripTime I.a I.b)) (he : k' =ᵐ[stripTime V.a V.b] k) :
    ∫ γ, ‖capFamily V D (k₀ + ∫ s in Ico I.a V.a, k s) k' γ‖ ∂(capLabels V).ν ≤
      ∫ γ, ‖capFamily I D k₀ k γ‖ ∂(capLabels I).ν := by
  have ha := (hV (left_mem_Icc.mpr V.lt.le)).1
  have hi : IntegrableOn (fun s => capBudget D (k s)) (Icc I.a I.b) := capBudget_integrable D hk
  have h₁ : Ico I.a V.a ⊆ Icc I.a I.b :=
    Ico_subset_Icc_self.trans (Icc_subset_Icc_right (hV (left_mem_Icc.mpr V.lt.le)).2)
  have hd : Disjoint (Ico I.a V.a) (Icc V.a V.b) :=
    disjoint_left.mpr fun s h₂ h₃ => absurd h₂.2 (not_lt.mpr h₃.1)
  have hk' : Integrable k' (stripTime V.a V.b) :=
    (IntegrableOn.mono_set (t := Icc I.a I.b) hk hV).congr he.symm
  rw [capFamily_budget V D hk',capFamily_budget I D hk]
  have h₂ : ∫ s, capBudget D (k' s) ∂stripTime V.a V.b = ∫ s in Icc V.a V.b, capBudget D (k s) :=
    integral_congr_ae (he.mono fun s hs => congrArg (capBudget D) hs)
  have h₃ := (capBudget_add D k₀ (∫ s in Ico I.a V.a, k s)).trans (add_le_add_right
    (capBudget_integral D (IntegrableOn.mono_set (t := Icc I.a I.b) hk h₁)) _)
  rw [h₂]
  refine (add_le_add_left h₃ _).trans ?_
  rw [add_assoc,← setIntegral_union hd measurableSet_Icc (hi.mono_set h₁) (hi.mono_set hV)]
  exact add_le_add_right (setIntegral_mono_set hi (.of_forall fun s => capBudget_nonneg D (k s))
    (union_subset h₁ hV).eventuallyLE) _

omit [CompleteSpace X] [SeparableSpace X] in
/-- The births before t split at the left end of a subinterval. -/
theorem births_split {I V : Window S} (hV : Icc V.a V.b ⊆ Icc I.a I.b)
    (hk : Integrable k (stripTime I.a I.b)) (he : k' =ᵐ[stripTime V.a V.b] k) {t : ℝ}
    (ht : t ∈ Icc V.a V.b) : (k₀ + ∫ s in Ico I.a V.a, k s) + ∫ s in Ico V.a t, k' s =
      k₀ + ∫ s in Ico I.a t, k s := by
  have ha := (hV (left_mem_Icc.mpr V.lt.le)).1
  have hm : Ico I.a t ⊆ Icc I.a I.b :=
    Ico_subset_Icc_self.trans (Icc_subset_Icc_right (hV ht).2)
  have h₁ : ∫ s in Ico V.a t, k' s = ∫ s in Ico V.a t, k s :=
    integral_congr_ae (he.filter_mono (ae_mono (Measure.restrict_mono_set volume
      (Ico_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)))))
  have hd : Disjoint (Ico I.a V.a) (Ico V.a t) :=
    disjoint_left.mpr fun s h₂ h₃ => absurd h₂.2 (not_lt.mpr h₃.1)
  have h₂ : IntegrableOn k (Ico I.a V.a) :=
    IntegrableOn.mono_set (t := Icc I.a I.b) hk ((Ico_subset_Ico_right ht.1).trans hm)
  have h₃ : IntegrableOn k (Ico V.a t) :=
    IntegrableOn.mono_set (t := Icc I.a I.b) hk ((Ico_subset_Ico_left ha).trans hm)
  rw [h₁,add_assoc,← setIntegral_union hd measurableSet_Ico h₂ h₃,Ico_union_Ico_eq_Ico ha ht.1]

end Budget

section Closure

variable {S : ℝ} {J : Set ℝ}

/-- An interval of positive length in the prefix has the closure `[c,d]` with `c < d`. The interval
and its closure carry the same Lebesgue measure. -/
theorem exists_window (hJ : J.OrdConnected) (hn : J.Nontrivial) (hs : J ⊆ Icc 0 S) :
    ∃ V : Window S, closure J = Icc V.a V.b ∧ Ioo V.a V.b ⊆ J ∧ J ⊆ Icc V.a V.b ∧
      volume.restrict J = stripTime V.a V.b := by
  have hb : BddBelow J := ⟨0,fun x hx => (hs hx).1⟩
  have hc : BddAbove J := ⟨S,fun x hx => (hs hx).2⟩
  obtain ⟨x,hx,y,hy,hxy⟩ := hn.exists_lt
  have hab : sInf J < sSup J := (csInf_le hb hx).trans_lt (hxy.trans_le (le_csSup hc hy))
  have hi : J ⊆ Icc (sInf J) (sSup J) := subset_Icc_csInf_csSup hb hc
  have ho : Ioo (sInf J) (sSup J) ⊆ J :=
    IsConnected.Ioo_csInf_csSup_subset ⟨⟨x,hx⟩,hJ.isPreconnected⟩ hb hc
  have hS : Icc (sInf J) (sSup J) ⊆ Icc 0 S :=
    Icc_subset_Icc (le_csInf ⟨x,hx⟩ fun z hz => (hs hz).1) (csSup_le ⟨x,hx⟩ fun z hz => (hs hz).2)
  refine ⟨⟨_,_,hab,hS⟩,(closure_minimal hi isClosed_Icc).antisymm ?_,ho,hi,
    Measure.restrict_congr_set ?_⟩
  · exact (closure_Ioo hab.ne).symm.subset.trans (closure_mono ho)
  · exact hi.eventuallyLE.antisymm (Ioo_ae_eq_Icc.symm.le.trans ho.eventuallyLE)

end Closure

end Curvature.ProductSlab.FixedPhase

namespace Curvature.ProductSlab.Impulse.ShortData

open Restart.Completed (HomOne Graph)

variable {S : ℝ} {D : ProductSlab.Data S} {Λ K ε M η N : ℝ} {h : ShortChart D Λ K ε M η N}
    {C_S Kb : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [SeparableSpace X] (P : ShortData h C_S Kb X) {I : Window S} (z : Graph (chartWeight η))
    (F : HomForcing I.a I.b)

/-- The state of the completed wave at the left end of a later interval. -/
def stateAt {V : Window S} (hV : Icc V.a V.b ⊆ Icc I.a I.b) : Graph (chartWeight η) :=
  P.solution I z F ⟨V.a,hV (left_mem_Icc.mpr V.lt.le)⟩

/-- The new initial coefficient `p(c) = h_in + ∫_{[a,c)} h_s ds`. -/
theorem initial_state {V : Window S} (hV : Icc V.a V.b ⊆ Icc I.a I.b) :
    P.initial V (P.stateAt z F hV) =
      P.initial I z + ∫ s in Ico I.a V.a, P.impulse.birth (P.corrected I (z,F)) s :=
  P.solution_inverse I z F ⟨V.a,hV (left_mem_Icc.mpr V.lt.le)⟩

theorem birth_state {V : Window S} (hV : Icc V.a V.b ⊆ Icc I.a I.b) :
    P.impulse.birth (P.corrected V (P.stateAt z F hV,shrink hV F))
      =ᵐ[stripTime V.a V.b] P.impulse.birth (P.corrected I (z,F)) := by
  refine P.impulse.birth_congr ?_
  rw [stateAt,P.corrected_shrink z F hV]
  exact shrink_ae hV _

/-- The completed wave from the state at c and the restricted source is the restricted wave. -/
theorem solution_state {V : Window S} (hV : Icc V.a V.b ⊆ Icc I.a I.b) (t : Icc V.a V.b) :
    P.solution V (P.stateAt z F hV) (shrink hV F) t = P.solution I z F ⟨t,hV t.2⟩ := by
  have hc := FixedPhase.births_split (k₀ := P.initial I z) hV
    (P.impulse.birth_source (P.corrected I (z,F))) (P.birth_state z F hV) t.2
  rw [← P.initial_state z F hV] at hc
  exact (P.solution_coefficient V _ _ t).trans ((congrArg (P.impulse.A (windowIn V t)) hc).trans
    (P.solution_coefficient I z F ⟨t,hV t.2⟩).symm)

/-- The budget of the construction on a closed subinterval from the restricted wave and source is
at most the budget on I. -/
theorem budget_state {V : Window S} (hV : Icc V.a V.b ⊆ Icc I.a I.b) {g g' : ℝ → HomOne}
    (hg : g =ᵐ[stripTime I.a I.b] P.corrected I (z,F))
    (hg' : g' =ᵐ[stripTime V.a V.b] P.corrected V (P.stateAt z F hV,shrink hV F)) :
    ∫ γ, ‖FixedPhase.capFamily V P.impulse (P.initial V (P.stateAt z F hV))
        (P.impulse.birth g') γ‖ ∂(FixedPhase.capLabels V).ν ≤
      ∫ γ, ‖FixedPhase.capFamily I P.impulse (P.initial I z) (P.impulse.birth g) γ‖
        ∂(FixedPhase.capLabels I).ν := by
  have hc := P.impulse.birth_congr hg
  have hi : Integrable (P.impulse.birth g) (stripTime I.a I.b) :=
    (P.impulse.birth_source (P.corrected I (z,F))).congr hc.symm
  have ha : Ico I.a V.a ⊆ Icc I.a I.b := Ico_subset_Icc_self.trans
    (Icc_subset_Icc_right (hV (left_mem_Icc.mpr V.lt.le)).2)
  have h₀ : P.initial V (P.stateAt z F hV) =
      P.initial I z + ∫ s in Ico I.a V.a, P.impulse.birth g s := by
    rw [P.initial_state z F hV]
    exact congrArg (_ + ·) (integral_congr_ae (hc.symm.filter_mono (ae_mono
      (Measure.restrict_mono_set volume ha))))
  rw [h₀]
  refine FixedPhase.capFamily_restrict P.impulse hV hi (P.impulse.birth_congr (hg'.trans ?_))
  rw [stateAt,P.corrected_shrink z F hV]
  exact (shrink_ae hV _).trans (hg.symm.filter_mono (ae_mono (time_mono hV)))

end Curvature.ProductSlab.Impulse.ShortData
