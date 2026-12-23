import Curvature.ProductSlab.Completed.Approximation
import Curvature.ProductSlab.Completed.Completion
import Curvature.Wave.Normal.CompactWave

/-!
# Existence and uniqueness of the completed waves

For `st:restart:completed-wave:evolution`. For data at any time s of the closed window in `E₀` with
a source in `L¹(I;L²)`, or in `E_*` with a source in `L²(I;Ḣ¹)`, there is exactly one path with
values in the same space which solves the wave equation in the sense of distributions. It is the
limit of smooth waves with bounded supports, as in `EnergyCompletion` and `GraphCompletion`.
-/

open Filter MeasureTheory Module Set Metric TopologicalSpace
open scoped ContDiff Topology ENNReal Curvature.Sobolev.Homogeneous
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Optical.NormalizedPhase.Interval
open _root_.Curvature.Sobolev.Homogeneous (Test)
open Restart.Completed (HomOne Square Energy Graph energyTest graphTest)
open Wave (dx)
open Wave.Normal

section Classes

theorem homOne_ext {u v : HomOne} (h : (u.value : Space → ℂ) =ᵐ[volume] v.value) : u = v :=
  Subtype.ext (Lp.ext h)

theorem energy_ext {u v : Energy} (h₁ : (u.fst.value : Space → ℂ) =ᵐ[volume] v.fst.value)
    (h₂ : (u.snd : Space → ℂ) =ᵐ[volume] v.snd) : u = v := by
  have h : (u.fst,u.snd) = (v.fst,v.snd) := Prod.ext (homOne_ext h₁) (Lp.ext h₂)
  exact WithLp.ofLp_injective 1 h

theorem graph_ext {θ : Ioc (0:ℝ) 1} {u v : Graph θ}
    (h₁ : ((Graph.position u).value : Space → ℂ) =ᵐ[volume] (Graph.position v).value)
    (h₂ : ((Graph.velocity u).value : Space → ℂ) =ᵐ[volume] (Graph.velocity v).value) : u = v :=
  Graph.ext (homOne_ext h₁) (homOne_ext h₂)

variable {a b Λ : ℝ} {N : NormalMetric a b Λ} {y y' : C(Icc a b, Energy)} {F : ℝ → Space → ℂ}
  {s : Icc a b}

/-- A wave in `C(I;E₀)` is determined by its source and its data at one time. -/
theorem energy_unique (h : WaveEquation N (energyPosition N.lt.le y) (energyVelocity N.lt.le y) F)
    (h' : WaveEquation N (energyPosition N.lt.le y') (energyVelocity N.lt.le y') F)
    (hs : y s = y' s) : y = y' := by
  have he {z : C(Icc a b, Energy)} {t : ℝ} (ht : t ∈ Icc a b) :
      projIcc a b N.lt.le t = ⟨t,ht⟩ := projIcc_of_mem _ ht
  have hu := path_unique (energy_cauchy (η := ⟨1,one_pos,le_rfl⟩) N.lt.le y)
    (energy_cauchy (η := ⟨1,one_pos,le_rfl⟩) N.lt.le y') h.time h'.time (h.box.trans h'.box.symm)
    s.2 (by rw [energyPosition,energyPosition,projIcc_val,hs])
    (by rw [energyVelocity,energyVelocity,projIcc_val,hs])
  refine ContinuousMap.ext fun t => ?_
  have k := hu t t.2
  simp only [energyPosition,energyVelocity,projIcc_val] at k
  exact energy_ext k.1 k.2

variable {θ : Ioc (0:ℝ) 1} {z z' : C(Icc a b, Graph θ)}

/-- A wave in `C(I;E_*)` is determined by its source and its data at one time. -/
theorem graph_unique (h : WaveEquation N (graphPosition N.lt.le z) (graphVelocity N.lt.le z) F)
    (h' : WaveEquation N (graphPosition N.lt.le z') (graphVelocity N.lt.le z') F)
    (hs : z s = z' s) : z = z' := by
  have hu := path_unique (graph_cauchy N.lt.le z) (graph_cauchy N.lt.le z') h.time h'.time
    (h.box.trans h'.box.symm) s.2 (by rw [graphPosition,graphPosition,projIcc_val,hs])
    (by rw [graphVelocity,graphVelocity,projIcc_val,hs])
  refine ContinuousMap.ext fun t => ?_
  have k := hu t t.2
  simp only [graphPosition,graphVelocity,projIcc_val] at k
  exact graph_ext k.1 k.2

/-- Waves in the two classes with the same source and data coincide at every time. -/
theorem energy_graph_unique
    (h : WaveEquation N (energyPosition N.lt.le y) (energyVelocity N.lt.le y) F)
    (h' : WaveEquation N (graphPosition N.lt.le z) (graphVelocity N.lt.le z) F)
    (hφ : ((y s).fst.value : Space → ℂ) =ᵐ[volume] (Graph.position (z s)).value)
    (hW : ((y s).snd : Space → ℂ) =ᵐ[volume] (Graph.velocity (z s)).value) (t : Icc a b) :
    (y t).fst = Graph.position (z t) ∧
      ((y t).snd : Space → ℂ) =ᵐ[volume] (Graph.velocity (z t)).value := by
  have hu := path_unique (energy_cauchy (η := θ) N.lt.le y) (graph_cauchy N.lt.le z) h.time h'.time
    (h.box.trans h'.box.symm) s.2 (by rw [energyPosition,graphPosition,projIcc_val]; exact hφ)
    (by rw [energyVelocity,graphVelocity,projIcc_val]; exact hW)
  have k := hu t t.2
  simp only [energyPosition,graphPosition,energyVelocity,graphVelocity,projIcc_val] at k
  exact ⟨homOne_ext k.1,k.2⟩

/-- The smooth wave with test data at the time s and a compactly supported smooth source. -/
theorem test_wave (N : NormalMetric a b Λ) (s : Icc a b) (v w : Test ℂ) {G : ℝ × Space → ℂ}
    (hG : ContDiff ℝ ∞ G) (hk : HasCompactSupport G) : ∃ (f : ℝ × Space → ℂ) (h : StripField a b f),
      (∀ p ∈ strip a b, N.wave f p = G p) ∧ h.slice s = v ∧ (h.vel N).slice s = w := by
  obtain ⟨R₁,h₁⟩ := v.hasCompactSupport.isCompact.isBounded.subset_ball (0 : Space)
  obtain ⟨R₂,h₂⟩ := w.hasCompactSupport.isCompact.isBounded.subset_ball (0 : Space)
  obtain ⟨R₃,h₃⟩ := hk.isCompact.isBounded.subset_ball (0 : ℝ × Space)
  let R := max 1 (max R₁ (max R₂ R₃))
  have hR {E X : Type} [NormedAddCommGroup X] [Zero E] {g : X → E} {r : ℝ}
      (hg : tsupport g ⊆ ball 0 r) (hr : r ≤ R) {x : X} (hx : R ≤ ‖x‖) : g x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h =>
      (hr.trans hx).not_gt (mem_ball_zero_iff.mp (hg h))
  have r₁ : R₁ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have r₂ : R₂ ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have r₃ : R₃ ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨f,f₁,f₂,f₃,f₄,f₅⟩ := N.compact_wave (R₀ := R) (one_pos.trans_le (le_max_left _ _))
    v.contDiff w.contDiff hG.contDiffOn (fun x hx => hR h₁ r₁ hx) (fun x hx => hR h₂ r₂ hx)
    (fun t _ x hx => hR h₃ r₃ (hx.trans (norm_snd_le (t,x)))) s.2
  have h : StripField a b f := ⟨N.lt,f₁,_,fun t ht x hx => f₅ t ht x hx.le⟩
  exact ⟨f,h,f₂,DFunLike.ext _ _ f₃,DFunLike.ext _ _ f₄⟩

end Classes

variable {S : ℝ} {D : Data S} {W : Window S} {Λ K ε M η : ℝ} (hc : CommonChart D W Λ K ε M η)
  (s : W.J)
include hc

/-- Smooth approximation of a wave in `C(I;E₀)` with any data and source. -/
theorem CommonChart.energy_solution (F : SumForcing W.a W.b) (z : Energy) :
    ∃ (f : ℕ → ℝ × Space → ℂ) (h : ∀ j, StripField W.a W.b (f j)) (G : ℕ → SumForcing W.a W.b)
      (y : C(Icc W.a W.b, Energy)), (∀ j, ∀ᵐ t ∂stripTime W.a W.b,
        (fun x => hc.cut.normal.wave (f j) (t,x)) =ᵐ[volume] G j t) ∧ Tendsto G atTop (𝓝 F) ∧
      y s = z ∧ EnergyCompletion hc h F y := by
  obtain ⟨ζ,G,g,hζ,hG,hg⟩ := sum_approximation z F
  choose f h f₁ f₂ f₃ using fun j =>
    test_wave hc.cut.normal s (ζ j).1 (ζ j).2 (hg j).1 (hg j).2.1
  have hF (j) : ∀ᵐ t ∂stripTime W.a W.b,
      (fun x => hc.cut.normal.wave (f j) (t,x)) =ᵐ[volume] G j t := by
    filter_upwards [(hg j).2.2.slices,ae_restrict_mem measurableSet_Icc] with t ht hm
    refine EventuallyEq.trans (.of_eq (funext fun x => ?_)) ht
    exact f₁ j (t,x) ⟨hm,mem_univ x⟩
  have hz : Tendsto (fun j => (h j).energyPath hc.cut.normal s) atTop (𝓝 z) := by
    refine hζ.congr fun j => ?_
    change _ = energyTest ((h j).slice s,((h j).vel hc.cut.normal).slice s)
    rw [f₂ j,f₃ j]
  obtain ⟨y,hy,e⟩ := hc.energy_completion h s hF hG hz
  exact ⟨f,h,G,y,hF,hG,hy,e⟩

/-- Smooth approximation of a wave in `C(I;E_*)` with any data and source. -/
theorem CommonChart.graph_solution (F : HomForcing W.a W.b) (z : Graph (chartWeight η)) :
    ∃ (f : ℕ → ℝ × Space → ℂ) (h : ∀ j, StripField W.a W.b (f j)) (G : ℕ → HomForcing W.a W.b)
      (y : C(Icc W.a W.b, Graph (chartWeight η))), (∀ j, ∀ᵐ t ∂stripTime W.a W.b,
        (fun x => hc.cut.normal.wave (f j) (t,x)) =ᵐ[volume] (G j t).value) ∧
      Tendsto G atTop (𝓝 F) ∧ y s = z ∧ GraphCompletion hc h F y := by
  obtain ⟨ζ,G,g,hζ,hG,hg⟩ := hom_approximation z F
  choose f h f₁ f₂ f₃ using fun j =>
    test_wave hc.cut.normal s (ζ j).1 (ζ j).2 (hg j).1 (hg j).2.1
  have hF (j) : ∀ᵐ t ∂stripTime W.a W.b,
      (fun x => hc.cut.normal.wave (f j) (t,x)) =ᵐ[volume] (G j t).value := by
    filter_upwards [(hg j).2.2.slices,ae_restrict_mem measurableSet_Icc] with t ht hm
    refine EventuallyEq.trans (.of_eq (funext fun x => ?_)) ht
    exact f₁ j (t,x) ⟨hm,mem_univ x⟩
  have hz : Tendsto (fun j => (h j).graphPath hc.cut.normal (chartWeight η) s) atTop (𝓝 z) := by
    refine hζ.congr fun j => ?_
    change _ = graphTest (chartWeight η) ((h j).slice s,((h j).vel hc.cut.normal).slice s)
    rw [f₂ j,f₃ j]
  obtain ⟨y,hy,e⟩ := hc.graph_completion h s hF hG hz
  exact ⟨f,h,G,y,hF,hG,hy,e⟩

/-- `st:restart:completed-wave:evolution` (2), existence and uniqueness. -/
theorem CommonChart.energy_wave (F : SumForcing W.a W.b) (z : Energy) :
    ∃! y : C(Icc W.a W.b, Energy), y s = z ∧ WaveEquation hc.cut.normal
      (energyPosition W.lt.le y) (energyVelocity W.lt.le y) fun t => F t := by
  obtain ⟨f,h,G,y,-,-,hy,e⟩ := hc.energy_solution s F z
  exact ⟨y,⟨hy,e.equation⟩,fun y' hy' => energy_unique (N := hc.cut.normal) (s := s) hy'.2
    e.equation (hy'.1.trans hy.symm)⟩

/-- `st:restart:completed-wave:evolution` (1), existence and uniqueness. -/
theorem CommonChart.graph_wave (F : HomForcing W.a W.b) (z : Graph (chartWeight η)) :
    ∃! y : C(Icc W.a W.b, Graph (chartWeight η)), y s = z ∧ WaveEquation hc.cut.normal
      (graphPosition W.lt.le y) (graphVelocity W.lt.le y) fun t => (F t).value := by
  obtain ⟨f,h,G,y,-,-,hy,e⟩ := hc.graph_solution s F z
  exact ⟨y,⟨hy,e.equation⟩,fun y' hy' => graph_unique (N := hc.cut.normal) (s := s) hy'.2
    e.equation (hy'.1.trans hy.symm)⟩

end Curvature.ProductSlab
