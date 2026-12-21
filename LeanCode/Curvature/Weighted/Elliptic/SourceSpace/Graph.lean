import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# The graph of agreement of two source classes

Step 1 of `st:a3-jacobi:weaker`. The two entries have their own
representatives. The first is a fixed pointwise multiple of
the second. The relation is closed by taking a common subsequence
with almost everywhere convergence. The Banach product uses the
sum of the two norms.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Weighted.Elliptic

scoped instance four_ge : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {M E : Type*} [MeasurableSpace M] {μ : Measure M}
    [NormedAddCommGroup E] [NormedSpace ℝ E]

structure SourceReading (μ : Measure M) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  repr : E → M → V
  add : ∀ x y, repr (x + y) =ᵐ[μ] repr x + repr y
  smul : ∀ (c : ℝ) x, repr (c • x) =ᵐ[μ] c • repr x
  ext : ∀ {x y}, repr x =ᵐ[μ] repr y → x = y
  subseq : ∀ {u : ℕ → E} {x : E}, Tendsto u atTop (𝓝 x) →
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ p ∂μ, Tendsto (fun n => repr (u (k n)) p) atTop (𝓝 (repr x p))

namespace SourceReading

def lp (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (μ : Measure M)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : SourceReading μ (Lp V p μ) V where
  repr x := x
  add := Lp.coeFn_add
  smul := Lp.coeFn_smul
  ext := Lp.ext
  subseq h := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae

abbrev standard (μ : Measure M) := lp ℝ μ 2

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (R : SourceReading μ E V) (w : M → ℝ)

def graph : Submodule ℝ (WithLp 1 (E × Lp V 4 μ)) where
  carrier := {u | R.repr u.fst =ᵐ[μ] fun p => w p • u.snd p}
  zero_mem' := by
    have hz : R.repr 0 =ᵐ[μ] 0 := by simpa using R.smul 0 0
    refine hz.trans ?_
    filter_upwards [Lp.coeFn_zero V 4 μ] with p hp
    change 0 = w p • (0 : Lp V 4 μ) p
    rw [hp,Pi.zero_apply,smul_zero]
  add_mem' {x y} hx hy := by
    refine (R.add x.fst y.fst).trans ?_
    change R.repr x.fst =ᵐ[μ] _ at hx
    change R.repr y.fst =ᵐ[μ] _ at hy
    filter_upwards [hx,hy,Lp.coeFn_add x.snd y.snd] with p hp hq he
    change R.repr x.fst p + R.repr y.fst p = w p • (x.snd + y.snd) p
    rw [hp,hq,he,Pi.add_apply,smul_add]
  smul_mem' c x hx := by
    refine (R.smul c x.fst).trans ?_
    change R.repr x.fst =ᵐ[μ] _ at hx
    filter_upwards [hx,Lp.coeFn_smul c x.snd] with p hp he
    change c • R.repr x.fst p = w p • (c • x.snd) p
    rw [hp,he,Pi.smul_apply,smul_comm]

theorem closed : IsClosed (R.graph w : Set (WithLp 1 (E × Lp V 4 μ))) := by
  apply IsSeqClosed.isClosed
  intro u x hu hx
  have hx₁ : Tendsto (fun n => (u n).fst) atTop (𝓝 x.fst) :=
    ((WithLp.fstL 1 ℝ E (Lp V 4 μ)).continuous.tendsto x).comp hx
  have hx₂ : Tendsto (fun n => (u n).snd) atTop (𝓝 x.snd) :=
    ((WithLp.sndL 1 ℝ E (Lp V 4 μ)).continuous.tendsto x).comp hx
  obtain ⟨k,hk,h₁⟩ := R.subseq hx₁
  obtain ⟨m,hm,h₂⟩ := (tendstoInMeasure_of_tendsto_Lp (hx₂.comp hk.tendsto_atTop)).exists_seq_tendsto_ae
  have hh (n : ℕ) : R.repr (u n).fst =ᵐ[μ] fun p => w p • (u n).snd p := hu n
  change R.repr x.fst =ᵐ[μ] fun p => w p • x.snd p
  filter_upwards [h₁,h₂,ae_all_iff.mpr hh] with p hp hq he
  refine tendsto_nhds_unique (hp.comp hm.tendsto_atTop) ?_
  exact (tendsto_const_nhds.smul hq).congr' (.of_forall fun n => (he (k (m n))).symm)

instance complete [CompleteSpace E] [CompleteSpace V] : CompleteSpace (R.graph w) :=
  (R.closed w).isComplete.completeSpace_coe

theorem agree (u : R.graph w) : R.repr u.val.fst =ᵐ[μ] fun p => w p • u.val.snd p := u.property

theorem norm_eq (u : R.graph w) : ‖u‖ₑ = ‖u.val.fst‖ₑ + ‖u.val.snd‖ₑ := by
  rw [← ofReal_norm,show ‖u‖ = ‖u.val.fst‖ + ‖u.val.snd‖ from WithLp.prod_norm_eq_of_L1 u.val,
    ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),ofReal_norm,ofReal_norm]

theorem unique {u v : R.graph w} (he : u.val.snd =ᵐ[μ] v.val.snd) : u = v := by
  have hs : R.repr u.val.fst =ᵐ[μ] R.repr v.val.fst := by
    refine (R.agree w u).trans (EventuallyEq.trans ?_ (R.agree w v).symm)
    exact he.mono fun p hp => congrArg (w p • ·) hp
  exact Subtype.ext ((WithLp.equiv _ _).injective (Prod.ext (R.ext hs) (Lp.ext he)))

end SourceReading
end Curvature.Weighted.Elliptic
