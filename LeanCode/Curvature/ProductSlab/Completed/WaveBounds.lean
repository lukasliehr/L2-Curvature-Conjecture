import Curvature.ProductSlab.Completed.PathFaces

/-!
# Estimates of the completed waves

Theorem `st:restart:completed-wave:evolution`, the estimates in (1) and (2). A wave in `C(I;E₀)` or
`C(I;E_*)` with any admissible source is the limit of smooth waves with bounded supports. All norms
in the compact estimates converge along this sequence, so the compact estimates hold for the wave
with the same constants, for every initial time and both time directions.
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

variable {S : ℝ} {D : Data S} {W : Window S} {Λ K ε M η : ℝ} (hc : CommonChart D W Λ K ε M η)

section Tools

theorem ofReal_limit (c : ℝ) {u : ℕ → ℝ≥0∞} {a : ℝ≥0∞} (h : Tendsto u atTop (𝓝 a)) :
    Tendsto (fun j => ENNReal.ofReal c * u j) atTop (𝓝 (ENNReal.ofReal c * a)) :=
  ENNReal.Tendsto.const_mul h (.inr ENNReal.ofReal_ne_top)

theorem ofReal_mul_lt {c : ℝ} {a : ℝ≥0∞} (h : a < ⊤) : ENNReal.ofReal c * a < ⊤ :=
  ENNReal.mul_lt_top ENNReal.ofReal_lt_top h

end Tools

section Energy

variable {F : SumForcing W.a W.b} {y : C(Icc W.a W.b, Energy)}
  (e : WaveEquation hc.cut.normal (energyPosition W.lt.le y) (energyVelocity W.lt.le y)
    fun t => F t)
include e

/-- Smooth waves approximating a given wave in `C(I;E₀)`. -/
theorem CommonChart.energy_approximation : ∃ (f : ℕ → ℝ × Space → ℂ)
    (h : ∀ j, StripField W.a W.b (f j)) (G : ℕ → SumForcing W.a W.b),
      (∀ j, ∀ᵐ t ∂stripTime W.a W.b,
        (fun x => hc.cut.normal.wave (f j) (t,x)) =ᵐ[volume] G j t) ∧
      Tendsto G atTop (𝓝 F) ∧ EnergyCompletion hc h F y := by
  let s : W.J := ⟨W.a,left_mem_Icc.mpr W.lt.le⟩
  obtain ⟨f,h,G,y',hF,hG,hy,k⟩ := hc.energy_solution s F (y s)
  obtain rfl : y' = y := energy_unique (N := hc.cut.normal) (s := s) k.equation e hy
  exact ⟨f,h,G,hF,hG,k⟩

/-- `st:restart:completed-wave:evolution` (2), the first energy estimate. -/
theorem CommonChart.energy_wave_bound (s : W.J) :
    (⨆ t : W.J, sizeOne (D.leaf t) (y t)) + D.positionFaces W y ≤
      ENNReal.ofReal (chartConstant K) * (sizeOne (D.leaf s) (y s) + D.sumNorm W F) := by
  obtain ⟨f,h,G,hF,hG,k⟩ := hc.energy_approximation e
  obtain ⟨φ,w,g,r⟩ := energy_fields W.lt.le y
  obtain ⟨-,-,-,-,l⟩ := k.faces_limit r.position
  have l₁ := hc.sizeOne_limit s k.path
  exact le_of_tendsto_of_tendsto' (l₁.1.add l) (ofReal_limit _ (l₁.2.add (hc.sum_limit hG)))
    fun j => hc.energy_estimate (h j) (hF j) s

theorem CommonChart.position_finite : D.positionFaces W y < ⊤ := by
  let s : W.J := ⟨W.a,left_mem_Icc.mpr W.lt.le⟩
  refine (le_add_self.trans (hc.energy_wave_bound e s)).trans_lt (ofReal_mul_lt ?_)
  exact ENNReal.add_lt_top.mpr ⟨(hc.sizeOne_le s _).trans_lt (ofReal_mul_lt enorm_lt_top),
    (hc.forcing_norms.1 F).1.trans_lt (ofReal_mul_lt enorm_lt_top)⟩

/-- The local trace of φ has square integrable weak derivatives `(∇_P,ℓ)` on every face. -/
theorem CommonChart.position_pairs {φ : ℝ × Space → ℂ}
    (hφ : Joint W.a W.b (energyPosition W.lt.le y) φ) (H : Face D W) :
    ∃ U V, H.WeakPair (fun _ : Unit => φ) U V ∧
      eLpNorm U 2 H.measure + eLpNorm V 2 H.measure ≤ D.positionFaces W y :=
  curve_pairs (fun _ => hφ) (hc.position_finite e) H

end Energy

section Smooth

variable {f : ℝ × Space → ℂ} (h : StripField W.a W.b f) (θ : Ioc (0:ℝ) 1)
include h

theorem Y_path : D.Y W (f ∘ incl : W.J × Space → ℂ) =
    (⨆ t : W.J, D.arraySize t (h.graphPath hc.cut.normal θ t)) +
      D.graphFaces W (f ∘ incl : W.J × Space → ℂ) := by
  refine congrArg (· + D.graphFaces W (f ∘ incl : W.J × Space → ℂ)) (iSup_congr fun t => ?_)
  refine congrArg₂ (· + ·) (secondNorm_path (θ := θ) h (h.vel hc.cut.normal) t) ?_
  rw [gradTimeNorm_path hc h t,StripField.graphPath,h.graph_velocity]

theorem Z_path : D.Z W (f ∘ incl : W.J × Space → ℂ) =
    ⨆ t : W.J, sizeZ (D.leaf t) (Graph.position (h.graphPath hc.cut.normal θ t)) :=
  iSup_congr fun t => by rw [gradNorm_path h t,StripField.graphPath,h.graph_position]

theorem Z₀_path (s : W.J) : D.Z₀ W (f ∘ incl : W.J × Space → ℂ) s =
    sizeZ (D.leaf s) (Graph.position (h.graphPath hc.cut.normal θ s)) := by
  rw [Framed.Z₀,gradNorm_path h s,StripField.graphPath,h.graph_position]

end Smooth

section Graph

variable {F : HomForcing W.a W.b} {y : C(Icc W.a W.b, Graph (chartWeight η))}

/-- Convergence of the norms in the compact estimates along smooth waves. -/
structure GraphNorms (D : Data S) (W : Window S) (f : ℕ → ℝ × Space → ℂ) (F : HomForcing W.a W.b)
    (y : C(Icc W.a W.b, Graph (chartWeight η))) : Prop where
  Y : Tendsto (fun j => D.Y W (f j ∘ incl : W.J × Space → ℂ)) atTop (𝓝 (D.pathY W y))
  Z : Tendsto (fun j => D.Z W (f j ∘ incl : W.J × Space → ℂ)) atTop (𝓝 (D.pathZ W y))
  JF : Tendsto (fun j => D.JF W (f j ∘ incl : W.J × Space → ℂ)) atTop (𝓝 (D.homNorm W F))
  BF : Tendsto (fun j => D.BF W (f j ∘ incl : W.J × Space → ℂ)) atTop (𝓝 (D.homTime W F))
  D₂ : ∀ s : W.J, Tendsto (fun j => D.D₂ W (f j ∘ incl : W.J × Space → ℂ) s) atTop
    (𝓝 (sizeTwo (D.leaf s) (y s)))
  Z₀ : ∀ s : W.J, Tendsto (fun j => D.Z₀ W (f j ∘ incl : W.J × Space → ℂ) s) atTop
    (𝓝 (sizeZ (D.leaf s) (Graph.position (y s))))

include hc in
theorem CommonChart.graph_norms_limit {f : ℕ → ℝ × Space → ℂ} {h : ∀ j, StripField W.a W.b (f j)}
    {G : ℕ → HomForcing W.a W.b} (hF : ∀ j, ∀ᵐ t ∂stripTime W.a W.b,
      (fun x => hc.cut.normal.wave (f j) (t,x)) =ᵐ[volume] (G j t).value)
    (hG : Tendsto G atTop (𝓝 F)) (k : GraphCompletion hc h F y) : GraphNorms D W f F y := by
  obtain ⟨φ,w,g,m,H,r⟩ := graph_fields W.lt.le y
  obtain ⟨-,-,-,-,l⟩ := k.faces_limit r.gradient
  refine ⟨?_,?_,?_,?_,fun s => ?_,fun s => ?_⟩
  · exact ((hc.arraySize_limit k.path).add l).congr fun j => (Y_path hc (h j) _).symm
  · exact (hc.position_limit ⟨W.a,left_mem_Icc.mpr W.lt.le⟩ k.path).1.congr
      fun j => (Z_path hc (h j) _).symm
  · exact (hc.hom_limit hG).1.congr fun j => (hom_path hc (h j) (hF j)).1.symm
  · exact (hc.hom_limit hG).2.congr fun j => (hom_path hc (h j) (hF j)).2.symm
  · exact (hc.sizeTwo_limit s k.path).congr fun j => (graph_path hc (h j) s _).symm
  · exact (hc.position_limit s k.path).2.congr fun j => (Z₀_path hc (h j) _ s).symm

variable (e : WaveEquation hc.cut.normal (graphPosition W.lt.le y) (graphVelocity W.lt.le y)
    fun t => (F t).value)
include e

/-- Smooth waves approximating a given wave in `C(I;E_*)`. -/
theorem CommonChart.graph_approximation : ∃ (f : ℕ → ℝ × Space → ℂ)
    (h : ∀ j, StripField W.a W.b (f j)), GraphCompletion hc h F y ∧ GraphNorms D W f F y := by
  let s : W.J := ⟨W.a,left_mem_Icc.mpr W.lt.le⟩
  obtain ⟨f,h,G,y',hF,hG,hy,k⟩ := hc.graph_solution s F (y s)
  obtain rfl : y' = y := graph_unique (N := hc.cut.normal) (s := s) k.equation e hy
  exact ⟨f,h,k,hc.graph_norms_limit hF hG k⟩

/-- `st:restart:completed-wave:evolution` (1), the bounds of Y and Z by the data and the source
with the norm `J_F` and with the norm `B_F`. -/
theorem CommonChart.graph_wave_bound (s : W.J) :
    (D.pathY W y ≤ ENNReal.ofReal (chartConstant K) * (sizeTwo (D.leaf s) (y s) +
        D.homNorm W F + ENNReal.ofReal η * sizeZ (D.leaf s) (Graph.position (y s))) ∧
      D.pathZ W y ≤ ENNReal.ofReal (chartConstant K) *
        (sizeZ (D.leaf s) (Graph.position (y s)) + sizeTwo (D.leaf s) (y s) + D.homNorm W F)) ∧
    D.pathY W y ≤ ENNReal.ofReal (chartConstant K) * (sizeTwo (D.leaf s) (y s) +
        D.homTime W F + ENNReal.ofReal η * sizeZ (D.leaf s) (Graph.position (y s))) ∧
      D.pathZ W y ≤ ENNReal.ofReal (chartConstant K) *
        (sizeZ (D.leaf s) (Graph.position (y s)) + sizeTwo (D.leaf s) (y s) + D.homTime W F) := by
  obtain ⟨f,h,-,n⟩ := hc.graph_approximation e
  have hb (j) := hc.path_bounds (h j) s
  exact ⟨⟨le_of_tendsto_of_tendsto' n.Y (ofReal_limit _ (((n.D₂ s).add n.JF).add
      (ofReal_limit _ (n.Z₀ s)))) fun j => (hb j).homogeneous.1,
    le_of_tendsto_of_tendsto' n.Z (ofReal_limit _ (((n.Z₀ s).add (n.D₂ s)).add n.JF))
      fun j => (hb j).homogeneous.2⟩,
    le_of_tendsto_of_tendsto' n.Y (ofReal_limit _ (((n.D₂ s).add n.BF).add
      (ofReal_limit _ (n.Z₀ s)))) fun j => (hb j).homogeneous_time.1,
    le_of_tendsto_of_tendsto' n.Z (ofReal_limit _ (((n.Z₀ s).add (n.D₂ s)).add n.BF))
      fun j => (hb j).homogeneous_time.2⟩

/-- The bound `Z ≤ C(Z₀ + Y)`. -/
theorem CommonChart.graph_transport (s : W.J) : D.pathZ W y ≤ ENNReal.ofReal (chartConstant K) *
    (sizeZ (D.leaf s) (Graph.position (y s)) + D.pathY W y) := by
  obtain ⟨f,h,-,n⟩ := hc.graph_approximation e
  exact le_of_tendsto_of_tendsto' n.Z (ofReal_limit _ ((n.Z₀ s).add n.Y))
    fun j => (hc.path_bounds (h j) s).transport

/-- The weighted graph supremum with the constant 3C, for both norms of the source. -/
theorem CommonChart.graph_weighted (s : W.J) {θ : ℝ} (h₁ : η ≤ θ) (h₂ : θ ≤ 1) :
    (⨆ t : W.J, (sizeTwo (D.leaf t) (y t) +
        ENNReal.ofReal θ * sizeZ (D.leaf t) (Graph.position (y t)))) ≤
      ENNReal.ofReal (3 * chartConstant K) * (sizeTwo (D.leaf s) (y s) + D.homNorm W F +
        ENNReal.ofReal θ * sizeZ (D.leaf s) (Graph.position (y s))) ∧
    (⨆ t : W.J, (sizeTwo (D.leaf t) (y t) +
        ENNReal.ofReal θ * sizeZ (D.leaf t) (Graph.position (y t)))) ≤
      ENNReal.ofReal (3 * chartConstant K) * (sizeTwo (D.leaf s) (y s) + D.homTime W F +
        ENNReal.ofReal θ * sizeZ (D.leaf s) (Graph.position (y s))) := by
  obtain ⟨f,h,k,n⟩ := hc.graph_approximation e
  have hb (j) := hc.weighted (h j).tests s h₁ h₂
  have l : Tendsto (fun j => ⨆ t : W.J, D.D₂ W (f j ∘ incl : W.J × Space → ℂ) t +
      ENNReal.ofReal θ * D.gradNorm W (f j ∘ incl : W.J × Space → ℂ) t) atTop
      (𝓝 (⨆ t : W.J, (sizeTwo (D.leaf t) (y t) +
        ENNReal.ofReal θ * sizeZ (D.leaf t) (Graph.position (y t))))) :=
    (hc.weighted_limit k.path θ).congr fun j => iSup_congr fun t =>
      congrArg₂ (· + ENNReal.ofReal θ * ·) (graph_path hc (h j) t _).symm
        (Z₀_path hc (h j) _ t).symm
  exact ⟨le_of_tendsto_of_tendsto' l (ofReal_limit _ (((n.D₂ s).add n.JF).add
      (ofReal_limit _ (n.Z₀ s)))) fun j => (hb j).1,
    le_of_tendsto_of_tendsto' l (ofReal_limit _ (((n.D₂ s).add n.BF).add
      (ofReal_limit _ (n.Z₀ s)))) fun j => (hb j).2⟩

theorem CommonChart.frame_finite : D.frameFaces W y < ⊤ := by
  let s : W.J := ⟨W.a,left_mem_Icc.mpr W.lt.le⟩
  refine (le_add_self.trans (hc.graph_wave_bound e s).1.1).trans_lt (ofReal_mul_lt ?_)
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨(hc.sizeTwo_le s _).trans_lt
    (ofReal_mul_lt enorm_lt_top),(hc.forcing_norms.2.1 F).1.trans_lt (ofReal_mul_lt enorm_lt_top)⟩,
    ofReal_mul_lt ((hc.sizeZ_le s _).trans_lt (ofReal_mul_lt enorm_lt_top))⟩

/-- The local traces of `e_iφ` have square integrable weak derivatives `(∇_P,ℓ)` on every face. -/
theorem CommonChart.frame_pairs {g : Fin 3 → ℝ × Space → ℂ}
    (hg : ∀ a, Joint W.a W.b (graphGradient W.lt.le y a) (g a)) (H : Face D W) :
    ∃ U V, H.WeakPair (fun i z => ∑ a, D.legAt i z a • g a z) U V ∧
      eLpNorm U 2 H.measure + eLpNorm V 2 H.measure ≤ D.frameFaces W y := by
  have hf := hc.frame_finite e
  rw [frameFaces_eq hg] at hf ⊢
  have h₁ := le_iSup (fun H : Face D W => H.weakNorm fun i z => ∑ a, D.legAt i z a • g a z) H
  obtain ⟨U,V,p⟩ := Face.weakPair_of_finite (h₁.trans_lt hf)
  exact ⟨U,V,p,p.norm_eq.symm.trans_le h₁⟩

/-- The bound of Y with the additional term `η‖F‖_{L²(dV)}`. -/
theorem CommonChart.graph_inhomogeneous (s : W.J) (F' : ℝ × Space → ℂ) :
    D.pathY W y ≤ ENNReal.ofReal (chartConstant K) * (sizeTwo (D.leaf s) (y s) +
      D.homNorm W F + ENNReal.ofReal η * sizeZ (D.leaf s) (Graph.position (y s)) +
        ENNReal.ofReal η * D.total W 2 fun q : W.J × Space => F' (incl q)) :=
  (hc.graph_wave_bound e s).1.1.trans (mul_le_mul_right le_self_add _)

end Graph
end Curvature.ProductSlab
