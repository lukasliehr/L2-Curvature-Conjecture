import Curvature.ProductSlab.WaveTransfer.Maps

/-!
# From the exact wave to the retained-phase Cauchy maps

Proposition `st:homrestart:wave-transfer:maps`. The core maps `(Pf,TPf)` and `□Pf` have unique
bounded complex linear extensions A and R to X, with the weak velocity and the equation `□Pk = Rk`.
The maps `A(s)` are close to `U(s,0)A(0)` in the cap norms and invertible with the inverse bound
`2C_I'C_U`, and the extensions are the operators of impulse data with `C_R = α/η`.
-/

open Filter MeasureTheory Module Set TopologicalSpace Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Impulse (ShortChart SmoothPair capOpNorm capOpNorm_least halfWave spectralWeight)
open Optical.NormalizedPhase.Interval
open Restart.Completed (Graph HomOne)
open Strichartz (boxD partialD)
open Strichartz.FixedFace (WaveData box_wave partial_time window_ae)
open Wave.Normal

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {S : ℝ} {D : Data S} {Λ K ε M η : ℝ} {h : WaveData D Λ K ε M η} {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [SeparableSpace X]

local notation "i₀" => @zeroCap S D

namespace CoreData

section Extensions

variable (P : CoreData h X)

/-- The map A extends the core map `f ↦ (Pf,TPf)`. The values at every time, including both caps,
are the classes of the smooth half-wave and of its classical normal derivative. -/
def PathExtension (A : X →L[ℂ] C(Icc (0:ℝ) S, Graph (chartWeight η))) : Prop :=
  ∀ k f, SmoothPair f → P.spectral k =ᵐ[volume] f → ∀ t : D.full.J,
    ((Graph.position (A k t)).value : Space → ℂ) =ᵐ[volume]
        (fun x => halfWave D.phaseAt f (t,x)) ∧
      ((Graph.velocity (A k t)).value : Space → ℂ) =ᵐ[volume]
        fun x => partialD (D.setting D.full) (halfWave D.phaseAt f ∘ incl) 0 (t,x)

/-- The map R extends the core map `f ↦ □Pf` with the classical wave operator, in the `L⁶(dx)`
realization of almost every slice. -/
def SourceExtension (R : X →L[ℂ] HomForcing 0 S) : Prop :=
  ∀ k f, SmoothPair f → P.spectral k =ᵐ[volume] f → ∀ᵐ t : D.full.J ∂D.full.dt,
    ((R k t.val).value : Space → ℂ) =ᵐ[volume]
      fun x => boxD (D.setting D.full) (halfWave D.phaseAt f ∘ incl) (t,x)

theorem path_extension : P.PathExtension P.path := fun k f hf he t => by
  obtain ⟨h₁,h₂⟩ := P.path_core hf he t
  exact ⟨h₁,h₂.trans (.of_forall fun x =>
    (partial_time (halfWave_contDiffOn (h := h) hf) h.chart.cut (t,x)).symm)⟩

theorem path_extension_unique {A : X →L[ℂ] C(Icc (0:ℝ) S, Graph (chartWeight η))}
    (hA : P.PathExtension A) : A = P.path := by
  refine DFunLike.coe_injective (Continuous.ext_on P.core_dense A.continuous P.path.continuous ?_)
  rintro k ⟨f,hf,he⟩
  refine ContinuousMap.ext fun t => graph_ext ?_ ?_
  · exact (hA k f hf he t).1.trans (P.path_extension k f hf he t).1.symm
  · exact (hA k f hf he t).2.trans (P.path_extension k f hf he t).2.symm

theorem source_extension : P.SourceExtension P.R := fun k f hf he => by
  have hr := P.R_core hf he
  have hU := halfWave_contDiffOn (h := h) hf
  filter_upwards [ae_window (W := D.full) hr] with t ht
  exact ht.trans (.of_forall fun x => (box_wave hU h.chart.cut (t,x)).symm)

theorem source_extension_unique {R : X →L[ℂ] HomForcing 0 S} (hR : P.SourceExtension R) :
    R = P.R := by
  refine DFunLike.coe_injective (Continuous.ext_on P.core_dense R.continuous P.R.continuous ?_)
  rintro k ⟨f,hf,he⟩
  have hU := halfWave_contDiffOn (h := h) hf
  refine ResidualClass.unique (N := h.chart.cut.whole) (U := halfWave D.phaseAt f)
    (window_ae (W := D.full) (p := fun t => ((R k t).value : Space → ℂ) =ᵐ[volume]
      fun x => h.chart.cut.whole.wave (halfWave D.phaseAt f) (t,x)) ?_) (P.R_core hf he)
  filter_upwards [hR k f hf he] with t ht
  exact ht.trans (.of_forall fun x => box_wave hU h.chart.cut (t,x))

/-- The operator `A(s)k = (Pk,TPk)(s)` at the cap s. -/
def capMap (s : Icc (0:ℝ) S) : X →L[ℂ] Graph (chartWeight η) :=
  (ContinuousMap.evalCLM ℂ s).comp P.path

theorem capMap_apply (s : Icc (0:ℝ) S) (k : X) : P.capMap s k = P.path k s := rfl

theorem impulse_A {N : ℝ} (H : ShortChart D Λ K ε M η N)
    (hs : cauchyConstant K ^ 2 * P.C_I * P.α ≤ 1 / 2) (s : Icc (0:ℝ) S) :
    (P.impulse H hs).A s = P.capMap s := ContinuousLinearMap.ext fun _ => rfl

theorem capMap_zero : P.capMap i₀ = (P.A₀ : X →L[ℂ] Graph (chartWeight η)) :=
  ContinuousLinearMap.ext P.path_zero

/-- The comparison with the homogeneous evolution, with values in `[0,∞]`. -/
theorem compare_enorm (s : Icc (0:ℝ) S) (k : X) :
    ENNReal.ofReal (h.chart.cap s (P.capMap s k - h.chart.graphEvolution s i₀ (P.A₀ k))) ≤
      ENNReal.ofReal (cauchyConstant K * P.α) * spectralWeight (P.spectral k) := by
  refine (ENNReal.ofReal_le_ofReal (P.path_compare s k)).trans_eq ?_
  rw [ENNReal.ofReal_mul (mul_nonneg h.chart.cauchy_nonneg P.α_nonneg),
    ENNReal.ofReal_toReal (P.weight_top k)]

/-- The operators `A(s)` are isomorphisms with inverse bound `2C_I'C_U` from the cap norm and with
strongly continuous inverses. -/
theorem capMap_inverse (hs : cauchyConstant K ^ 2 * P.C_I * P.α ≤ 1 / 2) :
    (∀ s, (P.capMap s).IsInvertible) ∧
    (∀ s, capOpNorm (h.chart.cap s) (P.capMap s).inverse ≤ 2 * P.C_I * cauchyConstant K) ∧
    ∀ y, Continuous fun s => (P.capMap s).inverse y := by
  obtain ⟨i₁,i₂,-,i₃⟩ := (P.impulse (shortChart h) hs).inverse
  simp only [P.impulse_A (shortChart h) hs] at i₁ i₂ i₃
  refine ⟨i₁,fun s => ?_,i₃⟩
  rw [mul_assoc]
  exact capOpNorm_least (mul_nonneg zero_le_two
    (mul_nonneg P.C_I_nonneg h.chart.cauchy_nonneg)) (i₂ s)

/-- The impulse data over the slab of the core data with the stated fields. -/
theorem exists_impulse (hs : cauchyConstant K ^ 2 * P.C_I * P.α ≤ 1 / 2) :
    ∃ Q : Impulse.Data (shortChart h).slab (chartWeight η) X,
      (chartWeight η : ℝ) = η ∧ Q.cap = h.chart.cap ∧ Q.src = h.chart.srcNorm ∧
      Q.spectral = P.spectral ∧ Q.A₀ = P.A₀ ∧ (∀ k : X, Q.path k = P.path k) ∧
      (∀ k : X, Q.source k = P.R k) ∧
      Q.C_R = P.α / η ∧ Q.C_U = cauchyConstant K ∧ Q.C_I = P.C_I ∧
      Q.M_A = cauchyConstant K * (P.initialNorm + P.α) :=
  ⟨P.impulse (shortChart h) hs,h.chart_constants.1,rfl,rfl,rfl,rfl,fun _ => rfl,fun _ => rfl,
    rfl,rfl,rfl,rfl⟩

end Extensions

/-- **Proposition** `st:homrestart:wave-transfer:maps`. Let `C_U²C_I'α ≤ 1/2`. The core maps
`(Pf,TPf)` and `□Pf` have exactly one bounded complex linear extension A into `C([0,S];E_*)` and R
into `L²([0,S];Ḣ¹)`. The velocity is the weak normal derivative, `□Pk = Rk` on the open slab and
`‖dRk‖_{L²(dV)} ≤ α‖λk‖₂` for every k. At every cap
`‖(A(s) - U(s,0)A(0))k‖_{*,s} ≤ C_Uα‖λk‖₂`, the operator `A(s)` is a bounded isomorphism with
`‖A(s)⁻¹‖_{(*,s)→X} ≤ 2C_I'C_U`, and `s ↦ A(s)⁻¹y` is continuous. The extensions are the operators
of impulse data over the slab of the core data, with the weight η, the given cap and source norms,
`C_R = α/η`, the constant `C_U` and `M_A = C_U(‖A(0)‖_{X→(*,0)} + α)`. -/
theorem wave_transfer (P : CoreData h X) (hs : cauchyConstant K ^ 2 * P.C_I * P.α ≤ 1 / 2) :
    (P.PathExtension P.path ∧ ∀ A : X →L[ℂ] C(Icc (0:ℝ) S, Graph (chartWeight η)),
      P.PathExtension A → A = P.path) ∧
    (P.SourceExtension P.R ∧ ∀ R : X →L[ℂ] HomForcing 0 S, P.SourceExtension R → R = P.R) ∧
    (∀ k : X, WaveEquation h.chart.cut.whole (graphPosition D.pos.le (P.path k))
      (graphVelocity D.pos.le (P.path k)) fun t => (P.R k t).value) ∧
    (∀ k : X, D.homNorm D.full (P.R k) ≤ ENNReal.ofReal P.α * spectralWeight (P.spectral k)) ∧
    P.capMap i₀ = (P.A₀ : X →L[ℂ] Graph (chartWeight η)) ∧
    (∀ (s : Icc (0:ℝ) S) (k : X),
      ENNReal.ofReal (h.chart.cap s (P.capMap s k - h.chart.graphEvolution s i₀ (P.A₀ k))) ≤
        ENNReal.ofReal (cauchyConstant K * P.α) * spectralWeight (P.spectral k)) ∧
    (∀ s : Icc (0:ℝ) S, (P.capMap s).IsInvertible) ∧
    (∀ s : Icc (0:ℝ) S,
      capOpNorm (h.chart.cap s) (P.capMap s).inverse ≤ 2 * P.C_I * cauchyConstant K) ∧
    (∀ y : Graph (chartWeight η), Continuous fun s => (P.capMap s).inverse y) ∧
    ∃ Q : Impulse.Data (shortChart h).slab (chartWeight η) X,
      (chartWeight η : ℝ) = η ∧ Q.cap = h.chart.cap ∧ Q.src = h.chart.srcNorm ∧
      Q.spectral = P.spectral ∧ Q.A₀ = P.A₀ ∧ (∀ k : X, Q.path k = P.path k) ∧
      (∀ k : X, Q.source k = P.R k) ∧
      Q.C_R = P.α / η ∧ Q.C_U = cauchyConstant K ∧ Q.C_I = P.C_I ∧
      Q.M_A = cauchyConstant K * (P.initialNorm + P.α) := by
  have i := P.capMap_inverse hs
  refine And.intro (And.intro P.path_extension ?_) ?_
  · intro A hA
    exact P.path_extension_unique hA
  refine And.intro (And.intro P.source_extension ?_) ?_
  · intro R hR
    exact P.source_extension_unique hR
  refine And.intro P.path_equation ?_
  refine And.intro P.R_homNorm ?_
  refine And.intro P.capMap_zero ?_
  refine And.intro P.compare_enorm ?_
  refine And.intro i.1 ?_
  refine And.intro i.2.1 ?_
  refine And.intro i.2.2 ?_
  exact P.exists_impulse hs

end CoreData
end Curvature.ProductSlab
