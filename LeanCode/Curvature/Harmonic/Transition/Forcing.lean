import Curvature.Harmonic.Transition.Identities
import Curvature.Harmonic.Transition.Inverse.Basic

/-!
# The forcing term of the transition equation

Step 2 of `st:fd019-2:atlas`. The two differentiated errors in the
inverse matrix are paired with fixed derivatives of the limit transition.
Those derivatives are bounded on the chosen compact closure. No bound
on derivatives of the limit approaching the boundary of the overlap
is needed.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.Transition.InverseConvergence

open FixedChart (MetricField Strong)
open RicciCoordinates (part coord_regular)

variable {U V : Set X} {A : ℕ → MetricField} {B : MetricField} {T : Scalar}

theorem mono (h : InverseConvergence U A B) (ho : IsOpen V) (hs : V ⊆ U) :
    InverseConvergence V A B := by
  have hm := Measure.restrict_mono_set (volume : Measure X) hs
  exact ⟨ho, fun n => (h.smooth n).mono hs, h.limit_smooth.mono hs, h.uniform.mono hs,
    h.value.mono_measure hm, fun i => (h.first i).mono_measure hm,
    fun k i => (h.second k i).mono_measure hm⟩

private theorem reindex {p : ℝ≥0∞} {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (h : Strong (volume.restrict U) p A B) : Strong (volume.restrict U) p (A ∘ σ) B :=
  ⟨fun n => h.mem (σ n), h.limit, h.tendsto.comp hσ.tendsto_atTop⟩

theorem subseq (h : InverseConvergence U A B) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    InverseConvergence U (A ∘ σ) B :=
  ⟨h.isOpen, fun n => h.smooth (σ n), h.limit_smooth,
    h.uniform.seq_tendstoUniformlyOn σ hσ.tendsto_atTop, reindex hσ h.value,
    fun i => reindex hσ (h.first i), fun k i => reindex hσ (h.second k i)⟩

private theorem on_domain {f g : ℕ → Scalar} (ho : IsOpen U) (hs : closure V ⊆ U)
    (hf : Strong (volume.restrict V) 2 f 0) (he : ∀ n, EqOn (f n) (g n) U) :
    Strong (volume.restrict V) 2 g 0 := by
  have he' (n) : f n =ᵐ[volume.restrict V] g n :=
    ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hs)
      ((ae_restrict_mem ho.measurableSet).mono fun _ hx => he n hx)
  exact ⟨fun n => (hf.mem n).ae_eq (he' n), hf.limit, hf.tendsto.congr fun n =>
    eLpNorm_congr_ae ((he' n).sub EventuallyEq.rfl)⟩

private theorem product {p : ℝ≥0∞} {f f' : ℕ → Scalar} {u : Scalar}
    (ho : IsOpen U) (hc : IsCompact (closure V)) (hs : closure V ⊆ U)
    (hf : Strong (volume.restrict U) p f u) (hp : 2 ≤ p)
    (he : ∀ n, EqOn (u - f n) (f' n) U) (hT : ContDiffOn ℝ ∞ T U) :
    Strong (volume.restrict V) 2 (fun n x => f' n x * T x) 0 := by
  letI : IsFiniteMeasure (volume.restrict V) :=
    isFiniteMeasure_restrict.mpr ((measure_mono subset_closure).trans_lt hc.measure_lt_top).ne
  have h := (hf.mono_measure (Measure.restrict_mono_set _ (subset_closure.trans hs))).mono_exponent
    hp (by norm_num)
  have he' : Strong (volume.restrict V) 2 (fun n => u - f n) 0 := by
    refine ⟨fun n => h.limit.sub (h.mem n), MemLp.zero, ?_⟩
    simp only [sub_zero]
    exact h.tendsto.congr fun n => eLpNorm_sub_comm ..
  have hT' := hT.continuousOn.mono hs
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hT'
  have hm : MemLp T ⊤ (volume.restrict V) := by
    apply MemLp.mono_measure (Measure.restrict_mono_set _ subset_closure)
    exact memLp_top_of_bound (hT'.aestronglyMeasurable hc.measurableSet) C
      ((ae_restrict_mem hc.measurableSet).mono hC)
  have hconst : Strong (volume.restrict V) ⊤ (fun _ => T) T :=
    ⟨fun _ => hm, hm, by simp⟩
  simpa only [Pi.zero_apply, zero_mul] using!
    (on_domain ho hs he' he).mul (r := 2) hconst

private theorem sum {f : Fin 3 → Fin 3 → ℕ → Scalar}
    (hf : ∀ i j, Strong (volume.restrict V) 2 (f i j) 0) :
    Strong (volume.restrict V) 2 (fun n x => ∑ i, ∑ j, f i j n x) 0 := by
  simpa only [Pi.zero_apply, Finset.sum_const_zero] using!
    Strong.sum fun i => Strong.sum (hf i)

private theorem add {f g : ℕ → Scalar} (hf : Strong (volume.restrict V) 2 f 0)
    (hg : Strong (volume.restrict V) 2 g 0) :
    Strong (volume.restrict V) 2 (fun n x => f n x + g n x) 0 := by
  simpa only [Pi.zero_apply, add_zero] using! hf.add hg

private theorem part_sub {f g : Scalar} (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) (i : Fin 3) :
    EqOn (part i f - part i g) (part i (f - g)) U := by
  intro x hx
  have hd := (hf.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  have hd' := (hg.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  change _ = fderiv ℝ (f-g) x _
  rw [fderiv_sub hd hd']
  rfl

private theorem part_sub₂ {f g : Scalar} (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) (k i : Fin 3) :
    EqOn (part k (part i f) - part k (part i g)) (part k (part i (f - g))) U := by
  intro x hx
  have he := (part_sub ho hf hg i).eventuallyEq_of_mem (ho.mem_nhds hx)
  exact (part_sub ho (smooth_part ho hf i) (smooth_part ho hg i) k hx).trans
    (DFunLike.congr_fun he.fderiv_eq _)

private theorem lower (h : InverseConvergence U A B)
    (hc : IsCompact (closure V)) (hs : closure V ⊆ U) (hT : ContDiffOn ℝ ∞ T U) :
    Strong (volume.restrict V) 2 (fun n => principal (B - A n) T) 0 := by
  unfold principal
  refine sum fun a b => product h.isOpen hc hs (h.entry a b) le_top (fun _ _ _ => rfl) ?_
  exact smooth_part h.isOpen (smooth_part h.isOpen hT b) a

private theorem one (h : InverseConvergence U A B)
    (hc : IsCompact (closure V)) (hs : closure V ⊆ U) (hT : ContDiffOn ℝ ∞ T U)
    (i a b : Fin 3) :
    Strong (volume.restrict V) 2 (fun n x => part i (fun y => (B - A n) y a b) x * T x) 0 :=
  product h.isOpen hc hs (h.first_entry i a b) (by norm_num)
    (fun n => part_sub h.isOpen (coord_regular h.limit_smooth a b)
      (coord_regular (h.smooth n) a b) i) hT

private theorem two (h : InverseConvergence U A B)
    (hc : IsCompact (closure V)) (hs : closure V ⊆ U) (hT : ContDiffOn ℝ ∞ T U)
    (k i a b : Fin 3) :
    Strong (volume.restrict V) 2
      (fun n x => part k (part i (fun y => (B - A n) y a b)) x * T x) 0 :=
  product h.isOpen hc hs (h.second_entry k i a b) le_rfl
    (fun n => part_sub₂ h.isOpen (coord_regular h.limit_smooth a b)
      (coord_regular (h.smooth n) a b) k i) hT

/-- All classical directional derivatives up to order two converge to
zero in L² on any set with compact closure in the overlap. -/
theorem forcing (h : InverseConvergence U A B) (hT : ContDiffOn ℝ ∞ T U)
    (hc : IsCompact (closure V)) (hs : closure V ⊆ U) :
    Small V 2 (fun n => principal (B - A n) T) := by
  have ho := h.isOpen
  have h₂ (a b) := smooth_part ho (smooth_part ho hT b) a
  have hd (n) := h.limit_smooth.sub (h.smooth n)
  intro l hl
  match l with
  | [] => exact h.lower hc hs hT
  | [i] =>
    refine on_domain ho hs (add (h.lower hc hs (smooth_part ho hT i))
      (sum fun a b => h.one hc hs (h₂ a b) i a b)) ?_
    exact fun n _ hx => (eq_sub_iff_add_eq.mp (principal_part ho hT (hd n) hx i))
  | [i,j] =>
    have h₃ (k a b) := smooth_part ho (h₂ a b) k
    refine on_domain ho hs (add (h.lower hc hs (h₂ i j))
      (sum fun a b => add (add (h.two hc hs (h₂ a b) i j a b)
        (h.one hc hs (h₃ j a b) i a b)) (h.one hc hs (h₃ i a b) j a b))) ?_
    exact fun n _ hx => (eq_sub_iff_add_eq.mp (principal_part₂ ho hT (hd n) hx i j))
  | _::_::_::_ => simp at hl

end Curvature.Harmonic.Transition.InverseConvergence
