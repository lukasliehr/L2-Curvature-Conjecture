import Curvature.ProductSlab.Completed.WaveBounds

/-!
# Second normal derivative and commutators of the completed waves

Theorem `st:restart:completed-wave:evolution` (1), the estimates which contain `aT²φ`. For a wave
in `C(I;E_*)` the second normal derivative is `T²φ = -F + Δφ + a·dφ`, the product `aT²φ` and the
commutators `[□,e_p]φ` are represented by functions in `L²(dV)`, and the preliminary bound of Y, the
commutator bound and the bound of `T²φ` hold with the constants of the compact estimates.
-/

open Filter MeasureTheory Module Set TopologicalSpace
open scoped ContDiff Distributions Topology ENNReal Curvature.Sobolev.Homogeneous
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Optical.NormalizedPhase.Interval
open _root_.Curvature.Sobolev (Gradient HasWeakDeriv)
open Restart.Completed (HomOne Energy Graph ofFunction sizeZ sizeOne sizeTwo)
open Wave.Normal (strip direction)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {S : ℝ} {D : Data S} {W : Window S} {Λ K ε M η : ℝ}

section Arrays

/-- The seminorms of a sequence which converges in the seminorm converge. -/
theorem seminorm_limit {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
    {u : ℕ → α → E} {v : α → E} (hu : ∀ j, AEStronglyMeasurable (u j) μ)
    (hv : AEStronglyMeasurable v μ)
    (l : Tendsto (fun j => eLpNorm (fun x => u j x - v x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (u j) 2 μ) atTop (𝓝 (eLpNorm v 2 μ)) := by
  refine error_limit (fun j => ?_) (fun j => ?_) l
  · refine le_trans (le_of_eq ?_) (eLpNorm_add_le hv ((hu j).sub hv) one_le_two)
    exact congrArg (eLpNorm · 2 μ) (funext fun q => (add_sub_cancel _ _).symm)
  · refine le_trans (le_of_eq ?_) (eLpNorm_sub_le (hu j) ((hu j).sub hv) one_le_two)
    exact congrArg (eLpNorm · 2 μ) (funext fun q => (sub_sub_cancel _ _).symm)

/-- The array `aT` of a scalar T, with `a = d log n`. -/
def Data.accArray (D : Data S) (W : Window S) (T : ℝ × Space → ℂ) (q : W.J × Space) :
    EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 fun p => D.accAt p (incl q) • T (incl q)

theorem accArray_norm (T : ℝ × Space → ℂ) (q : W.J × Space) :
    ‖D.accArray W T q‖ = lapseLen (D.setting W) q * ‖T (incl q)‖ := by
  have h (p : Fin 3) : ‖D.accArray W T q p‖ ^ 2 = D.accAt p (incl q) ^ 2 * ‖T (incl q)‖ ^ 2 := by
    change ‖D.accAt p (incl q) • T (incl q)‖ ^ 2 = _
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  rw [D.lapseLen_incl W q,EuclideanSpace.norm_eq]
  simp only [h]
  rw [← Finset.sum_mul,Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]

variable {f : ℝ × Space → ℂ} (hf : ContDiffOn ℝ ∞ f (strip W.a W.b)) (hc : D.Cut W Λ K)
include hf

theorem accTotal_eq : D.accTotal W (f ∘ incl : W.J × Space → ℂ) =
    D.total W 2 (D.accArray W (hc.normal.vel (hc.normal.vel f))) := by
  refine eLpNorm_congr_norm_ae (.of_forall fun q => ?_)
  have h : 0 ≤ lapseLen (D.setting W) q := Real.sqrt_nonneg _
  rw [hc.herm_acc hf q,accArray_norm,Real.norm_of_nonneg (mul_nonneg h (norm_nonneg _))]

theorem commTotal_eq : D.commTotal W (f ∘ incl : W.J × Space → ℂ) =
    ∑ p : Fin 3, D.total W 2 fun q : W.J × Space => D.commAt hc.normal p f (incl q) := by
  refine Finset.sum_congr rfl fun p _ => eLpNorm_congr_norm_ae (.of_forall fun q => ?_)
  rw [hc.herm_comm hf p q,norm_norm]
  rfl

end Arrays

section Second

variable (hc : CommonChart D W Λ K ε M η) {F : HomForcing W.a W.b}
  {y : C(Icc W.a W.b, Graph (chartWeight η))}
  {φ w F' : ℝ × Space → ℂ} {g m : Fin 3 → ℝ × Space → ℂ} {H : Fin 3 → Fin 3 → ℝ × Space → ℂ}

/-- Convergence of `‖aT²φ_j‖_{L²(dV)}` to `‖aT²φ‖_{L²(dV)}`. -/
theorem GraphCompletion.acceleration {hc : CommonChart D W Λ K ε M η} {f : ℕ → ℝ × Space → ℂ}
    {h : ∀ j, StripField W.a W.b (f j)} (k : GraphCompletion hc h F y)
    (r : GraphFields W.lt.le y φ w g m H) (hF : Joint W.a W.b (fun t => (F t).value) F') :
    MemLp (D.accArray W (limitTime D.toFramed F' g H)) 2 (D.vol W) ∧
      Tendsto (fun j => D.accTotal W (f j ∘ incl : W.J × Space → ℂ)) atTop
        (𝓝 (D.total W 2 (D.accArray W (limitTime D.toFramed F' g H)))) := by
  have l := (k.fields φ w F' g m H r hF).2.2.2.2.1
  set T := limitTime D.toFramed F' g H
  have hm : AEStronglyMeasurable (D.accArray W T) (D.vol W) := entries_measurable fun p => (l p).1.1
  have hj (j : ℕ) (p : Fin 3) : MemLp (fun q : W.J × Space =>
      D.accelAt hc.cut.normal p (f j) (incl q)) 2 (D.vol W) :=
    hc.cut.field_memLp ((h j).accelAt hc.cut.normal hc.cut p)
  have hu (j : ℕ) : AEStronglyMeasurable (D.accArray W
      (hc.cut.normal.vel (hc.cut.normal.vel (f j)))) (D.vol W) :=
    entries_measurable fun p => (hj j p).1
  refine ⟨⟨hm,(entries_square fun p => (l p).1.1).trans_lt (ENNReal.sum_lt_top.mpr
    fun p _ => (l p).1.2)⟩,(seminorm_limit hu hm ?_).congr
      fun j => (accTotal_eq (h j).smooth hc.cut).symm⟩
  have hs : Tendsto (fun j => ∑ p : Fin 3, D.total W 2 fun q : W.J × Space =>
      D.accelAt hc.cut.normal p (f j) (incl q) - D.accAt p (incl q) • T (incl q)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun p _ => (l p).2
  exact null_of_le hs fun j => entries_square fun p => (hj j p).1.sub (l p).1.1

variable (e : WaveEquation hc.cut.normal (graphPosition W.lt.le y) (graphVelocity W.lt.le y)
    fun t => (F t).value)
  (r : GraphFields W.lt.le y φ w g m H) (hF : Joint W.a W.b (fun t => (F t).value) F')
include e r hF

/-- The function `T²φ = -F + Δφ + a·dφ` is the weak derivative `n⁻¹∂_t` of the velocity, `aT²φ` is
square integrable and the preliminary bound of Y holds. The last bound is the one of `T²φ`. -/
theorem CommonChart.graph_preliminary :
    HasWeakDeriv volume (openStrip W.a W.b) [direction (d := 3) 0] w
      (fun z => hc.cut.normal.n z • limitTime D.toFramed F' g H z) ∧
    MemLp (D.accArray W (limitTime D.toFramed F' g H)) 2 (D.vol W) ∧
    (∀ s : W.J, D.pathY W y ≤
      ENNReal.ofReal (chartConstant K) * (sizeTwo (D.leaf s) (y s) + D.homNorm W F) +
        ENNReal.ofReal (chartConstant K * η) * (D.pathY W y + D.pathZ W y +
          sizeZ (D.leaf s) (Graph.position (y s))) +
        ENNReal.ofReal (chartConstant K) *
          D.total W 2 (D.accArray W (limitTime D.toFramed F' g H))) ∧
    (D.total W 2 fun q : W.J × Space => limitTime D.toFramed F' g H (incl q)) ≤
      (D.total W 2 fun q : W.J × Space => F' (incl q)) +
        ENNReal.ofReal √3 * (⨆ t : W.J, D.hessSize t (y t)) + ENNReal.ofReal η * D.pathZ W y := by
  obtain ⟨f,h,k,n⟩ := hc.graph_approximation e
  have l := k.fields φ w F' g m H r hF
  have l' := k.acceleration r hF
  refine ⟨l.2.2.2.1.weak 0,l'.1,fun s => ?_,l.2.2.2.2.2.2⟩
  exact le_of_tendsto_of_tendsto' n.Y (((ofReal_limit _ ((n.D₂ s).add n.JF)).add
    (ofReal_limit _ ((n.Y.add n.Z).add (n.Z₀ s)))).add (ofReal_limit _ l'.2))
      fun j => (hc.path_bounds (h j) s).preliminary

/-- The commutators `[□,e_p]φ = □(e_pφ) - e_pF` are represented by functions in `L²(dV)`. -/
theorem CommonChart.graph_commutator {P : ℝ × Space → Gradient 3 ℂ}
    (hP : Joint W.a W.b (fun t => (F t).gradient) P) :
    ∃ C : Fin 3 → ℝ × Space → ℂ, (∀ p, Measurable (C p)) ∧
      (∀ p, MemLp (fun q : W.J × Space => C p (incl q)) 2 (D.vol W)) ∧
      (∀ p, hc.cut.normal.box strip_sub (ofFunction volume (openStrip W.a W.b)
          fun z => ∑ a, D.legAt p z a • g a z) =
        ofFunction volume (openStrip W.a W.b) fun z => C p z + ∑ a, D.legAt p z a • P z a) ∧
      ∑ p, (D.total W 2 fun q : W.J × Space => C p (incl q)) ≤
        ENNReal.ofReal (chartConstant K * η) * (D.pathY W y + D.pathZ W y) +
          ENNReal.ofReal (chartConstant K) *
            D.total W 2 (D.accArray W (limitTime D.toFramed F' g H)) := by
  obtain ⟨f,h,k,n⟩ := hc.graph_approximation e
  have l := (k.fields φ w F' g m H r hF).2.2.2.2.2.1 P hP
  have l' := k.acceleration r hF
  choose C hC h₁ h₂ h₃ using l
  refine ⟨C,hC,h₁,h₃,?_⟩
  have hl : Tendsto (fun j => D.commTotal W (f j ∘ incl : W.J × Space → ℂ)) atTop
      (𝓝 (∑ p, (D.total W 2 fun q : W.J × Space => C p (incl q)))) := by
    refine (tendsto_finsetSum Finset.univ fun p _ => seminorm_limit (fun j =>
      (hc.cut.field_memLp ((h j).commAt hc.cut.normal p)).1) (h₁ p).1 (h₂ p)).congr fun j => ?_
    exact (commTotal_eq (h j).smooth hc.cut).symm
  exact le_of_tendsto_of_tendsto' hl ((ofReal_limit _ (n.Y.add n.Z)).add (ofReal_limit _ l'.2))
    fun j => (hc.path_bounds (h j) ⟨W.a,left_mem_Icc.mpr W.lt.le⟩).commutator

end Second
end Curvature.ProductSlab
