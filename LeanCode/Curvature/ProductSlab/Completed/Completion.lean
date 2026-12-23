import Curvature.ProductSlab.Completed.SecondLimit
import Curvature.ProductSlab.Completed.TimeBound

/-!
# Completion of smooth Cauchy paths

Lemma `st:fd160-1:path-limit`. Smooth waves on the closed strip with bounded spatial supports, whose
data at one time converge in `E₀` or `E_*` and whose sources converge in `L¹(I;L²)` or `L²(I;Ḣ¹)`,
have paths converging uniformly to a path with the limiting data and the limiting equation. The
structures `EnergyCompletion` and `GraphCompletion` collect the convergence of the fields, of the
face derivatives and, in the graph class, of the second order operators.
-/

open Filter MeasureTheory Module Set Metric TopologicalSpace
open scoped ContDiff Distributions Topology ENNReal Curvature.Sobolev.Homogeneous
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Optical.NormalizedPhase.Interval
open _root_.Curvature.Sobolev (Gradient HasWeakDeriv axis)
open Restart.Completed (HomOne Energy Graph leafVolume ofFunction sizeZ)
open Wave (dx)
open Wave.Normal

section Balls

variable {a b : ℝ} {u : ℕ → ℝ → Space → ℂ} {v : ℝ → Space → ℂ}

/-- Convergence in `C(I;L²(B))` on every ball B. -/
structure BallLimit (a b : ℝ) (u : ℕ → ℝ → Space → ℂ) (v : ℝ → Space → ℂ) : Prop where
  source : ∀ j, LocalCurve a b (u j)
  target : LocalCurve a b v
  limit : ∀ (x₀ : Space) (r : ℝ), Tendsto (fun j => ⨆ t : Icc a b,
    eLpNorm (fun x => u j t x - v t x) 2 (volume.restrict (ball x₀ r))) atTop (𝓝 0)

theorem UniformLimit.balls (h : UniformLimit a b u v) (hu : ∀ j, LocalCurve a b (u j))
    (hv : LocalCurve a b v) : BallLimit a b u v := by
  refine ⟨hu,hv,fun x₀ r => ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h (r + ‖x₀‖))
    (fun _ => zero_le) fun j => iSup_mono fun t => eLpNorm_mono_measure _
      (Measure.restrict_mono_set volume (ball_subset_ball' ?_))
  rw [dist_zero_right]

end Balls

variable {S : ℝ} {D : Data S} {W : Window S} {Λ K ε M η : ℝ}

/-- The conclusions of `st:fd160-1:path-limit` for the limit y in `C(I;E₀)`, with
`y(t) = (φ(t),W(t))`. -/
structure EnergyCompletion (hc : CommonChart D W Λ K ε M η) {f : ℕ → ℝ × Space → ℂ}
    (h : ∀ j, StripField W.a W.b (f j)) (F : SumForcing W.a W.b)
    (y : C(Icc W.a W.b, Energy)) : Prop where
  path : Tendsto (fun j => (h j).energyPath hc.cut.normal) atTop (𝓝 y)
  equation : WaveEquation hc.cut.normal (energyPosition W.lt.le y) (energyVelocity W.lt.le y)
    fun t => F t
  position : BallLimit W.a W.b (fun j t x => f j (t,x)) (energyPosition W.lt.le y)
  time : BallLimit W.a W.b (fun j t x => timeD W.a W.b (f j) (t,x))
    fun t x => hc.cut.normal.n (t,x) • energyVelocity W.lt.le y t x
  gradient : ∀ i, BallLimit W.a W.b (fun j t x => dx (f j) i (t,x)) (energyGradient W.lt.le y i)
  interior : ∀ φ w g, EnergyFields W.lt.le y φ w g →
    H1Limit W.a W.b f φ (Fin.cases (fun z => hc.cut.normal.n z • w z) g)
  faces : Tendsto (fun p => D.firstFaces W (waveDifference W f p)) atTop (𝓝 0)

/-- The conclusions of `st:fd160-1:path-limit` for the limit y in `C(I;E_*)`, with
`y(t) = (φ(t),W(t))`. The function `limitTime` is `T²φ = -F + Δφ + a·dφ`, and `secondAt` is the
array `(e_pe_qφ)` of a slice. -/
structure GraphCompletion (hc : CommonChart D W Λ K ε M η) {f : ℕ → ℝ × Space → ℂ}
    (h : ∀ j, StripField W.a W.b (f j)) (F : HomForcing W.a W.b)
    (y : C(Icc W.a W.b, Graph (chartWeight η))) : Prop where
  path : Tendsto (fun j => (h j).graphPath hc.cut.normal (chartWeight η)) atTop (𝓝 y)
  equation : WaveEquation hc.cut.normal (graphPosition W.lt.le y) (graphVelocity W.lt.le y)
    fun t => (F t).value
  position : BallLimit W.a W.b (fun j t x => f j (t,x)) (graphPosition W.lt.le y)
  time : BallLimit W.a W.b (fun j t x => timeD W.a W.b (f j) (t,x))
    fun t x => hc.cut.normal.n (t,x) • graphVelocity W.lt.le y t x
  gradient : ∀ i, BallLimit W.a W.b (fun j t x => dx (f j) i (t,x)) (graphGradient W.lt.le y i)
  faces : Tendsto (fun p => D.graphFaces W (waveDifference W f p)) atTop (𝓝 0)
  /-- Uniform convergence of `d²φ_j` in the geometric slice norms. -/
  second : Tendsto (fun j => ⨆ t : W.J, eLpNorm (fun x => (WithLp.toLp 2 fun p => WithLp.toLp 2
    fun q => D.frameD p (D.frameD q (f j)) ((t:ℝ),x) : Gradient 3 (Gradient 3 ℂ)) -
      D.secondAt t (y t) x) 2 (leafVolume (D.leaf t))) atTop (𝓝 0)
  /-- The limit array consists of the weak derivatives `e_p(e_qφ(t))` at every time. -/
  second_eq : ∀ (t : W.J) (q : Fin 3), ∃ G : Fin 3 → Space → ℂ,
    (∀ a, HasWeakDeriv volume ⊤ [axis a] (D.firstAt t (Graph.position (y t)) q) (G a)) ∧
      ∀ p x, D.secondAt t (y t) x p q = ∑ a, D.legAt p ((t:ℝ),x) a • G a x
  compare : ∀ t : W.J, 2⁻¹ * D.hessSize t (y t) ≤ D.secondSize t (y t) ∧
    D.secondSize t (y t) ≤ 2 * D.hessSize t (y t)
  fields : ∀ (φ w F' : ℝ × Space → ℂ) (g k : Fin 3 → ℝ × Space → ℂ)
    (H : Fin 3 → Fin 3 → ℝ × Space → ℂ), GraphFields W.lt.le y φ w g k H →
    Joint W.a W.b (fun t => (F t).value) F' →
    SecondLimits hc.cut.normal f φ w F' g k H ∧
    /- Convergence of `φ_j`, `dφ_j` and `Tφ_j` in `H¹(dt dx)` on interior cylinders. -/
    H1Limit W.a W.b f φ (Fin.cases (fun z => hc.cut.normal.n z • w z) g) ∧
    (∀ p, ∃ P, H1Limit W.a W.b (fun j => D.frameD p (f j)) (fun z => ∑ a, D.legAt p z a • g a z)
      P) ∧
    H1Limit W.a W.b (fun j => hc.cut.normal.vel (f j)) w
      (Fin.cases (fun z => hc.cut.normal.n z • limitTime D.toFramed F' g H z) k) ∧
    /- Convergence of `aT²φ_j` in `L²(dV)`. -/
    (∀ p, MemLp (fun q : W.J × Space =>
        D.accAt p (incl q) • limitTime D.toFramed F' g H (incl q)) 2 (D.vol W) ∧
      Tendsto (fun j => D.total W 2 fun q : W.J × Space =>
        D.accelAt hc.cut.normal p (f j) (incl q) -
          D.accAt p (incl q) • limitTime D.toFramed F' g H (incl q)) atTop (𝓝 0)) ∧
    /- Convergence of `[□,e_p]φ_j` in `L²(dV)` to `□(e_pφ) - e_p(□φ)`. -/
    (∀ P : ℝ × Space → Gradient 3 ℂ, Joint W.a W.b (fun t => (F t).gradient) P →
      ∀ p, ∃ C : ℝ × Space → ℂ, Measurable C ∧
        MemLp (fun q : W.J × Space => C (incl q)) 2 (D.vol W) ∧
        Tendsto (fun j => D.total W 2 fun q : W.J × Space =>
          D.commAt hc.cut.normal p (f j) (incl q) - C (incl q)) atTop (𝓝 0) ∧
        hc.cut.normal.box strip_sub (ofFunction volume (openStrip W.a W.b)
            fun z => ∑ a, D.legAt p z a • g a z) =
          ofFunction volume (openStrip W.a W.b) fun z => C z + ∑ a, D.legAt p z a • P z a) ∧
    /- The bound of `T²φ`. -/
    (D.total W 2 fun q : W.J × Space => limitTime D.toFramed F' g H (incl q)) ≤
      (D.total W 2 fun q : W.J × Space => F' (incl q)) +
        ENNReal.ofReal √3 * (⨆ t : W.J, D.hessSize t (y t)) +
          ENNReal.ofReal η * ⨆ t : W.J, sizeZ (D.leaf t) (Graph.position (y t))

section Completion

variable (hc : CommonChart D W Λ K ε M η) {f : ℕ → ℝ × Space → ℂ}
  (h : ∀ j, StripField W.a W.b (f j)) (s : W.J)

/-- Lemma `st:fd160-1:path-limit` for `i = 0`. -/
theorem CommonChart.energy_completion {F : ℕ → SumForcing W.a W.b} {F₀ : SumForcing W.a W.b}
    (hF : ∀ j, ∀ᵐ t ∂stripTime W.a W.b,
      (fun x => hc.cut.normal.wave (f j) (t,x)) =ᵐ[volume] F j t)
    (l : Tendsto F atTop (𝓝 F₀)) {z : Energy}
    (hz : Tendsto (fun j => (h j).energyPath hc.cut.normal s) atTop (𝓝 z)) :
    ∃ y : C(Icc W.a W.b, Energy), y s = z ∧ EnergyCompletion hc h F₀ y := by
  obtain ⟨y,hy,hs,he⟩ := hc.energy_limit h s hF l hz
  obtain ⟨l₁,l₂,l₃,-⟩ := energy_uniform hc.cut.normal h hy
  have hu {g : ℕ → ℝ × Space → ℂ} (hg : ∀ j, StripField W.a W.b (g j)) (j : ℕ) :
      LocalCurve W.a W.b fun t x => g j (t,x) := .of_continuous (hg j).smooth.continuousOn
  exact ⟨y,hs,hy,he,l₁.balls (hu h) (energyPosition_curve W.lt.le y),
    l₂.balls (hu fun j => (h j).timeD) ((energyVelocity_curve W.lt.le y).smul
      hc.cut.normal.smooth_n.continuousOn),
    fun i => (l₃ i).balls (hu fun j => (h j).dx i) (energyGradient_curve W.lt.le y i),
    fun φ w g e => (energy_first_limits hc.cut.normal h hy e).interior,
    hc.first_faces_cauchy h s hF l hz⟩

/-- Lemma `st:fd160-1:path-limit` for `i = *`. -/
theorem CommonChart.graph_completion {F : ℕ → HomForcing W.a W.b} {F₀ : HomForcing W.a W.b}
    (hF : ∀ j, ∀ᵐ t ∂stripTime W.a W.b,
      (fun x => hc.cut.normal.wave (f j) (t,x)) =ᵐ[volume] (F j t).value)
    (l : Tendsto F atTop (𝓝 F₀)) {z : Graph (chartWeight η)}
    (hz : Tendsto (fun j => (h j).graphPath hc.cut.normal (chartWeight η) s) atTop (𝓝 z)) :
    ∃ y : C(Icc W.a W.b, Graph (chartWeight η)), y s = z ∧ GraphCompletion hc h F₀ y := by
  obtain ⟨y,hy,hs,he⟩ := hc.graph_limit h s hF l hz
  obtain ⟨l₁,l₂,l₃,-⟩ := graph_uniform hc.cut.normal h hy
  have hu {g : ℕ → ℝ × Space → ℂ} (hg : ∀ j, StripField W.a W.b (g j)) (j : ℕ) :
      LocalCurve W.a W.b fun t x => g j (t,x) := .of_continuous (hg j).smooth.continuousOn
  refine ⟨y,hs,hy,he,l₁.balls (hu h) (graphPosition_curve W.lt.le y),
    l₂.balls (hu fun j => (h j).timeD) ((graphVelocity_curve W.lt.le y).smul
      hc.cut.normal.smooth_n.continuousOn),
    fun i => (l₃ i).balls (hu fun j => (h j).dx i) (graphGradient_curve W.lt.le y i),
    hc.graph_faces_cauchy h s hF l hz,?_,fun t => second_weak t (y t),
    fun t => hc.second_compare t (y t),fun φ w F' g k H e e' => ?_⟩
  · refine (hc.second_uniform hy).congr fun j => iSup_congr fun t => ?_
    exact (second_distance (h j) ((h j).vel hc.cut.normal) t (y t)).symm
  · have m := graph_second_limits hc.cut.normal h hy hF l e e'
    exact ⟨m,m.interior,m.frame hc.cut,m.normal hc.cut,
      fun p => hc.acceleration_limit h s hF l hz m p,
      fun P hP p => hc.commutator_limit h s hF l hz m hP p,hc.time_bound e e'.measurable⟩

end Completion
end Curvature.ProductSlab
