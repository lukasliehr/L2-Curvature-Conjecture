import Curvature.ProductSlab.Completed.PathLimit

/-!
# Vanishing sizes of the differences of smooth waves

For `st:fd160-1:path-limit`, the face derivatives and the volume norms. The compact estimates are
applied to the difference of two waves. Their right sides contain only the data and the source at
one time, so converging data and sources make the face derivative pairs uniformly Cauchy over the
faces, and the arrays `aT²φ` and `[□,e_p]φ` Cauchy in `L²(dV)`.
-/

open Filter MeasureTheory Module Set TopologicalSpace
open scoped ContDiff Topology ENNReal Curvature.Sobolev.Homogeneous
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Optical.NormalizedPhase.Interval
open Restart.Completed (HomOne Square Energy Graph sizeZ sizeOne sizeTwo metricSlope graphConstant
  energy_equivalence graph_equivalence)
open Wave.Normal

section Null

variable {ι : Type*} {l : Filter ι} {G H : ι → ℝ≥0∞} {c : ℝ≥0∞}

theorem null_mul (hc : c ≠ ⊤) (h : Tendsto G l (𝓝 0)) : Tendsto (fun i => c * G i) l (𝓝 0) := by
  simpa using ENNReal.Tendsto.const_mul h (Or.inr hc)

theorem null_add (h : Tendsto G l (𝓝 0)) (h' : Tendsto H l (𝓝 0)) :
    Tendsto (fun i => G i + H i) l (𝓝 0) := by
  simpa using h.add h'

theorem null_of_le (h : Tendsto G l (𝓝 0)) (hH : ∀ i, H i ≤ G i) : Tendsto H l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) hH

end Null

variable {S : ℝ} {D : Data S} {W : Window S} {Λ K ε M η : ℝ} (hc : CommonChart D W Λ K ε M η)

/-- The field `φ_i - φ_j` of a pair of waves on the window. -/
def waveDifference (W : Window S) (f : ℕ → ℝ × Space → ℂ) (p : ℕ × ℕ) : W.J × Space → ℂ :=
  (fun q => f p.1 q - f p.2 q) ∘ incl

section One

variable {f : ℝ × Space → ℂ} (h : StripField W.a W.b f) (s : W.J)
include hc

theorem CommonChart.first_faces {F : SumForcing W.a W.b} (hF : ∀ᵐ t ∂stripTime W.a W.b,
    (fun x => hc.cut.normal.wave f (t,x)) =ᵐ[volume] F t) :
    D.firstFaces W (f ∘ incl : W.J × Space → ℂ) ≤ ENNReal.ofReal (chartConstant K) *
      ENNReal.ofReal (Λ ^ (5/4:ℝ)) * (‖h.energyPath hc.cut.normal s‖ₑ + 1 * ‖F‖ₑ) := by
  have h₁ := (energy_equivalence (hc.leaf_slice s) (h.energyPath hc.cut.normal s)).1
  rw [ofReal_norm] at h₁
  have h₂ : D.sumNorm W F ≤ ENNReal.ofReal (Λ ^ (5/4:ℝ)) * ‖F‖ₑ := by
    refine (hc.forcing_norms.1 F).1.trans ?_
    gcongr
    · exact hc.cut.one_le_lam
    · norm_num
  refine (le_add_self.trans (hc.energy_estimate h hF s)).trans ?_
  rw [one_mul,mul_assoc]
  refine mul_le_mul_right ?_ _
  rw [mul_add]
  exact add_le_add h₁ h₂

/-- The factor of the graph estimates in the coordinate norms. -/
def graphSize (D : Data S) (W : Window S) (Λ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (graphConstant Λ * (1 + (metricSlope D.leaf W.a W.b).toReal))

theorem CommonChart.graph_data : D.D₂ W (f ∘ incl : W.J × Space → ℂ) s +
      ENNReal.ofReal (chartWeight η) * D.Z₀ W (f ∘ incl : W.J × Space → ℂ) s ≤
    graphSize D W Λ * ‖h.graphPath hc.cut.normal (chartWeight η) s‖ₑ := by
  have h₁ := (graph_equivalence (hc.leaf_slice s)
    (h.graphPath hc.cut.normal (chartWeight η) s)).1
  have h₂ : Graph.position (h.graphPath hc.cut.normal (chartWeight η) s) = h.position s :=
    h.graph_position (h.vel hc.cut.normal) _ s
  rw [ofReal_norm,h₂] at h₁
  rw [graph_path hc h s (chartWeight η),Framed.Z₀,gradNorm_path h]
  exact h₁

variable {F : HomForcing W.a W.b} (hF : ∀ᵐ t ∂stripTime W.a W.b,
    (fun x => hc.cut.normal.wave f (t,x)) =ᵐ[volume] (F t).value)
include hF h

theorem CommonChart.graph_source : D.JF W (f ∘ incl : W.J × Space → ℂ) ≤
    ENNReal.ofReal (Λ ^ (5/4:ℝ)) * ‖F‖ₑ := by
  rw [(hom_path hc h hF).1]
  exact (hc.forcing_norms.2.1 F).1

theorem CommonChart.graph_Y : D.Y W (f ∘ incl : W.J × Space → ℂ) ≤
    ENNReal.ofReal (chartConstant K) * (graphSize D W Λ *
      ‖h.graphPath hc.cut.normal (chartWeight η) s‖ₑ + ENNReal.ofReal (Λ ^ (5/4:ℝ)) * ‖F‖ₑ) := by
  refine (hc.path_bounds h s).homogeneous.1.trans (mul_le_mul_right ?_ _)
  have h₁ := hc.graph_data h s
  have h₂ := hc.graph_source h hF
  have h₃ : ENNReal.ofReal η ≤ ENNReal.ofReal (chartWeight η) :=
    ENNReal.ofReal_le_ofReal hc.weight_ge
  calc _ ≤ D.D₂ W (f ∘ incl : W.J × Space → ℂ) s + D.JF W (f ∘ incl : W.J × Space → ℂ) +
        ENNReal.ofReal (chartWeight η) * D.Z₀ W (f ∘ incl : W.J × Space → ℂ) s := by gcongr
    _ = (D.D₂ W (f ∘ incl : W.J × Space → ℂ) s +
        ENNReal.ofReal (chartWeight η) * D.Z₀ W (f ∘ incl : W.J × Space → ℂ) s) +
          D.JF W (f ∘ incl : W.J × Space → ℂ) := by abel
    _ ≤ _ := add_le_add h₁ h₂

omit hF in
theorem CommonChart.graph_Z : D.Z W (f ∘ incl : W.J × Space → ℂ) ≤
    ENNReal.ofReal (chartConstant K) *
      (ENNReal.ofReal (chartWeight η)⁻¹ * (graphSize D W Λ *
        ‖h.graphPath hc.cut.normal (chartWeight η) s‖ₑ) + D.Y W (f ∘ incl : W.J × Space → ℂ)) := by
  refine (hc.path_bounds h s).transport.trans (mul_le_mul_right (add_le_add ?_ le_rfl) _)
  have hw : (0:ℝ) < chartWeight η := (chartWeight η).2.1
  have h₁ : ENNReal.ofReal (chartWeight η)⁻¹ * ENNReal.ofReal (chartWeight η) = 1 := by
    rw [← ENNReal.ofReal_mul (inv_pos.mpr hw).le,inv_mul_cancel₀ hw.ne',ENNReal.ofReal_one]
  calc D.Z₀ W (f ∘ incl : W.J × Space → ℂ) s = ENNReal.ofReal (chartWeight η)⁻¹ *
        (ENNReal.ofReal (chartWeight η) * D.Z₀ W (f ∘ incl : W.J × Space → ℂ) s) := by
        rw [← mul_assoc,h₁,one_mul]
    _ ≤ _ := mul_le_mul_right (le_add_self.trans (hc.graph_data h s)) _

end One

section Sequences

variable {f : ℕ → ℝ × Space → ℂ} (h : ∀ j, StripField W.a W.b (f j)) (s : W.J)
include hc h

/-- The pairs `(∇_Pφ_j,ℓφ_j)` are uniformly Cauchy over the faces. -/
theorem CommonChart.first_faces_cauchy {F : ℕ → SumForcing W.a W.b} {F₀ : SumForcing W.a W.b}
    (hF : ∀ j, ∀ᵐ t ∂stripTime W.a W.b,
      (fun x => hc.cut.normal.wave (f j) (t,x)) =ᵐ[volume] F j t)
    (l : Tendsto F atTop (𝓝 F₀)) {z : Energy}
    (hz : Tendsto (fun j => (h j).energyPath hc.cut.normal s) atTop (𝓝 z)) :
    Tendsto (fun p => D.firstFaces W (waveDifference W f p)) atTop (𝓝 0) := by
  refine bounded_differences (A := ENNReal.ofReal (chartConstant K) *
    ENNReal.ofReal (Λ ^ (5/4:ℝ))) hz l
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ENNReal.one_ne_top fun p => ?_
  have h₁ := hc.first_faces ((h p.1).sub (h p.2)) s
    ((h p.1).sum_difference hc.cut.normal (h p.2) (hF p.1) (hF p.2))
  rw [StripField.energyPath_sub] at h₁
  exact h₁

variable {F : ℕ → HomForcing W.a W.b} {F₀ : HomForcing W.a W.b} (hF : ∀ j,
    ∀ᵐ t ∂stripTime W.a W.b, (fun x => hc.cut.normal.wave (f j) (t,x)) =ᵐ[volume] (F j t).value)
    (l : Tendsto F atTop (𝓝 F₀)) {z : Graph (chartWeight η)}
    (hz : Tendsto (fun j => (h j).graphPath hc.cut.normal (chartWeight η) s) atTop (𝓝 z))
include hF l

theorem CommonChart.source_cauchy :
    Tendsto (fun p => D.JF W (waveDifference W f p)) atTop (𝓝 0) :=
  null_of_le (null_mul ENNReal.ofReal_ne_top (differences l)) fun p =>
    hc.graph_source ((h p.1).sub (h p.2))
      ((h p.1).hom_difference hc.cut.normal (h p.2) (hF p.1) (hF p.2))

include hz

theorem CommonChart.Y_cauchy :
    Tendsto (fun p => D.Y W (waveDifference W f p)) atTop (𝓝 0) := by
  refine null_of_le (null_mul (c := ENNReal.ofReal (chartConstant K)) ENNReal.ofReal_ne_top
    (null_add (null_mul (c := graphSize D W Λ) ENNReal.ofReal_ne_top (differences hz))
    (null_mul (c := ENNReal.ofReal (Λ ^ (5/4:ℝ))) ENNReal.ofReal_ne_top (differences l))))
    fun p => ?_
  have h₁ := hc.graph_Y ((h p.1).sub (h p.2)) s
    ((h p.1).hom_difference hc.cut.normal (h p.2) (hF p.1) (hF p.2))
  rw [StripField.graphPath_sub] at h₁
  exact h₁

theorem CommonChart.Z_cauchy :
    Tendsto (fun p => D.Z W (waveDifference W f p)) atTop (𝓝 0) := by
  refine null_of_le (null_mul (c := ENNReal.ofReal (chartConstant K)) ENNReal.ofReal_ne_top
    (null_add (null_mul (c := ENNReal.ofReal (chartWeight η)⁻¹) ENNReal.ofReal_ne_top
      (null_mul (c := graphSize D W Λ) ENNReal.ofReal_ne_top (differences hz)))
    (hc.Y_cauchy h s hF l hz))) fun p => ?_
  have h₁ := hc.graph_Z ((h p.1).sub (h p.2)) s
  rw [StripField.graphPath_sub] at h₁
  exact h₁

/-- The pairs `(∇_P dφ_j,ℓ dφ_j)` are uniformly Cauchy over the faces. -/
theorem CommonChart.graph_faces_cauchy :
    Tendsto (fun p => D.graphFaces W (waveDifference W f p)) atTop (𝓝 0) :=
  null_of_le (hc.Y_cauchy h s hF l hz) fun _ => le_add_self

/-- The arrays `aT²φ_j` are Cauchy in `L²(dV)`. -/
theorem CommonChart.acceleration_cauchy :
    Tendsto (fun p => D.accTotal W (waveDifference W f p)) atTop (𝓝 0) :=
  null_of_le (null_add (null_mul ENNReal.ofReal_ne_top (hc.Y_cauchy h s hF l hz))
    (null_mul ENNReal.ofReal_ne_top (hc.source_cauchy h hF l))) fun p =>
      hc.acceleration ((h p.1).sub (h p.2)).tests

/-- The commutators `[□,e_p]φ_j` are Cauchy in `L²(dV)`. -/
theorem CommonChart.commutator_cauchy :
    Tendsto (fun p => D.commTotal W (waveDifference W f p)) atTop (𝓝 0) :=
  null_of_le (null_add (null_mul ENNReal.ofReal_ne_top (null_add (hc.Y_cauchy h s hF l hz)
    (hc.Z_cauchy h s hF l hz))) (null_mul ENNReal.ofReal_ne_top
      (hc.acceleration_cauchy h s hF l hz))) fun p =>
        (hc.path_bounds ((h p.1).sub (h p.2)) s).commutator

end Sequences
end Curvature.ProductSlab
