import Curvature.Harmonic.FixedChart.Basic
import Curvature.Sobolev.LocalTools

/-!
# Strong limits of the two ordered derivative arrays

For `sc:harmonic:strong-fixed-chart`, work on one open interior ball
with its restricted measure. Completeness supplies the two arrays.
Testing against smooth compactly supported functions identifies them
as derivatives of the prescribed limit of the metric fields.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.FixedChart

open Sobolev Extension.Ball.Density
open Sobolev.Ball (region)

section Strong

variable {E : Type*} [NormedAddCommGroup E] {μ ν : Measure Point} {p q : ℝ≥0∞}
    {f : ℕ → Point → E} {u v : Point → E}

theorem Strong.tends_toLp [Fact (1 ≤ p)] (hf : Strong μ p f u) :
    Tendsto (fun n => (hf.mem n).toLp (f n)) atTop (𝓝 (hf.limit.toLp u)) :=
  (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf.mem u hf.limit).mpr hf.tendsto

private theorem cauchy_toLp_iff [Fact (1 ≤ p)] (hf : ∀ n, MemLp (f n) p μ) :
    CauchySeq (fun n => (hf n).toLp (f n)) ↔
      Tendsto (fun ij : ℕ × ℕ => eLpNorm (f ij.1 - f ij.2) p μ) atTop (𝓝 0) := by
  rw [Lp.cauchySeq_Lp_iff_cauchySeq_eLpNorm]
  exact tendsto_congr fun ij =>
    eLpNorm_congr_ae ((hf ij.1).coeFn_toLp.sub (hf ij.2).coeFn_toLp)

theorem Strong.cauchy (hf : Strong μ p f u) (hp : 1 ≤ p) : CauchyIn μ p f := by
  letI : Fact (1 ≤ p) := ⟨hp⟩
  exact ⟨hf.mem,(cauchy_toLp_iff hf.mem).mp hf.tends_toLp.cauchySeq⟩

theorem CauchyIn.exists_strong [CompleteSpace E] (hf : CauchyIn μ p f) (hp : 1 ≤ p) :
    ∃ u, Strong μ p f u := by
  letI : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete ((cauchy_toLp_iff hf.mem).mpr hf.tendsto)
  refine ⟨u,hf.mem,Lp.memLp u,((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hu).congr ?_⟩
  exact fun n => eLpNorm_congr_ae ((hf.mem n).coeFn_toLp.sub EventuallyEq.rfl)

theorem Strong.unique (hf : Strong μ p f u) (hg : Strong μ p f v) (hp : 1 ≤ p) :
    u =ᵐ[μ] v := by
  letI : Fact (1 ≤ p) := ⟨hp⟩
  exact (hf.limit.toLp_eq_toLp_iff hg.limit).mp
    (tendsto_nhds_unique hf.tends_toLp hg.tends_toLp)

theorem Strong.congr (hf : Strong μ p f u) (he : u =ᵐ[μ] v) : Strong μ p f v :=
  ⟨hf.mem,hf.limit.ae_eq he,hf.tendsto.congr fun _ =>
    eLpNorm_congr_ae (EventuallyEq.rfl.sub he)⟩

theorem Strong.mono_measure (hf : Strong μ p f u) (hμ : ν ≤ μ) : Strong ν p f u :=
  ⟨fun n => (hf.mem n).mono_measure hμ,hf.limit.mono_measure hμ,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hf.tendsto
      (fun _ => zero_le) fun _ => eLpNorm_mono_measure _ hμ⟩

theorem Strong.mono_exponent [IsFiniteMeasure μ] (hf : Strong μ q f u)
    (hpq : p ≤ q) (hp : 1 ≤ p) : Strong μ p f u := by
  have he : 0 ≤ 1 / p.toReal - 1 / q.toReal := by
    rw [one_div,one_div,← ENNReal.toReal_inv,← ENNReal.toReal_inv]
    exact sub_nonneg.mpr (ENNReal.toReal_mono
      (ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hp).ne') (ENNReal.inv_le_inv.mpr hpq))
  have h := ENNReal.Tendsto.mul_const hf.tendsto
    (.inr (ENNReal.rpow_ne_top_of_nonneg he (measure_ne_top μ univ)))
  rw [zero_mul] at h
  exact ⟨fun n => (hf.mem n).mono_exponent hpq,hf.limit.mono_exponent hpq,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun n => eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq ((hf.mem n).sub hf.limit).1⟩

end Strong

/-- Apply the weak closure theorem to each ordered slot, with one and
the same limit of the undifferentiated metrics. -/
theorem local_jet_limit {c : Point} {r : ℝ} {g : ℕ → MetricField} {u : MetricField}
    (h : BoundedH₂ c r g) (hu : Strong (measure c r) 2 g u)
    (hp : CauchyIn (measure c r) 2 (fun n => D₁ (g n)))
    (ht : CauchyIn (measure c r) 2 (fun n => D₂ (g n))) :
    ∃ P T, JetLimit c r g u P T := by
  obtain ⟨P,hP⟩ := hp.exists_strong (by norm_num)
  obtain ⟨T,hT⟩ := ht.exists_strong (by norm_num)
  have h₀ : TendstoLocalL2 (region c r) g atTop u :=
    TendstoLocalL2.of_restrict hu.limit hu.tendsto
  have h₁ (i : Fin 3) : TendstoLocalL2 (region c r)
      (fun n x => D₁ (g n) x i) atTop (fun x => P x i) :=
    TendstoLocalL2.of_restrict (hP.limit.eval_piLp i) (tendsto_entry hP.tendsto i)
  have h₂ (i j : Fin 3) : TendstoLocalL2 (region c r)
      (fun n x => D₂ (g n) x i j) atTop (fun x => T x i j) :=
    TendstoLocalL2.of_restrict ((hT.limit.eval_piLp i).eval_piLp j)
      (tendsto_entry (tendsto_entry hT.tendsto i) j)
  exact ⟨P,T,⟨fun S hs hc => (h₀ S hs hc).1,fun i S hs hc => (h₁ i S hs hc).1,
    fun i j S hs hc => (h₂ i j S hs hc).1,
    fun i => HasWeakDeriv.closed (fun n => ((h.data n).gradient (by decide)).2 i) h₀ (h₁ i),
    fun i j => HasWeakDeriv.closed (fun n => (h.data n).hessian le_rfl i j) h₀ (h₂ i j)⟩,hP,hT⟩

end Curvature.Harmonic.FixedChart
