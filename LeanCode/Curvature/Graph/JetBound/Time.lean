import Curvature.Graph.JetBound.Composition

/-!
# Curves read along a fixed linear coordinate

Curves on the open time extension of the strip will be read along
the first coordinate of the time and slope space. The derivative
is the product of that fixed coordinate functional with the
ordinary velocity. Only a germ of the velocity law is needed.
-/

open Filter Set Finset
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Graph
variable {ι E F G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]


namespace JetBound
variable {n : ℕ} {x : ι → E} {w : ι → ℝ} {u : ι → ℝ → F}
    {v : ι → E → F} {f : ι → F → G}

theorem time (l : StrongDual ℝ E) (hv : JetBound n x w v)
    (hu : ∀ i, ∀ᶠ z in 𝓝 (x i), HasDerivAt (u i) (v i z) (l z)) :
    JetBound n x w (fun i => fderiv ℝ (u i ∘ l)) := by
  apply (hv.post (ContinuousLinearMap.smulRightL ℝ E F l)).congr
  intro i
  filter_upwards [hu i] with z hz
  exact (hz.hasFDerivAt.comp z l.hasFDerivAt).fderiv.symm

theorem time_succ (l : StrongDual ℝ E) (h₀ : JetBound 0 x w (fun i => u i ∘ l))
    (hv : JetBound n x w v)
    (hu : ∀ i, ∀ᶠ z in 𝓝 (x i), HasDerivAt (u i) (v i z) (l z)) :
    JetBound (n+1) x w (fun i => u i ∘ l) :=
  h₀.succ (time l hv hu)

theorem compose_derivative {b : ι → E → F}
    (hf : JetBound (n+1) (fun i => b i (x i)) (fun _ => 1) f)
    (hb : JetBound n x (fun _ => 1) b)
    (hd : JetBound n x w (fun i => fderiv ℝ (b i))) :
    JetBound n x w (fun i => fderiv ℝ (f i ∘ b i)) := by
  let L := ContinuousLinearMap.compL ℝ E F G
  have hh := ((hf.derivative.comp hb).post L).act hd
  refine hh.congr fun i => ?_
  have hd₁ := ((hf.smooth i).of_le (finite 1)).eventually (by simp)
  have he := (hb.smooth i).continuousAt.eventually hd₁
  filter_upwards [he,((hb.smooth i).of_le (finite 1)).eventually (by simp)] with z hz hz'
  exact (fderiv_comp z (hz.differentiableAt (by simp)) (hz'.differentiableAt (by simp))).symm

theorem time_comp {b : ι → E → F}
    (hf : JetBound (n+1) (fun i => b i (x i)) (fun _ => 1) f)
    (hb : JetBound n x (fun _ => 1) b) (d : E)
    (hd : JetBound n x w (fun i z => fderiv ℝ (b i) z d)) :
    JetBound n x w (fun i z => fderiv ℝ (f i ∘ b i) z d) := by
  have hh := (hf.derivative.comp hb).act hd
  refine hh.congr fun i => ?_
  have hd₁ := ((hf.smooth i).of_le (finite 1)).eventually (by simp)
  have he := (hb.smooth i).continuousAt.eventually hd₁
  filter_upwards [he,((hb.smooth i).of_le (finite 1)).eventually (by simp)] with z hz hz'
  rw [fderiv_comp z (hz.differentiableAt (by simp)) (hz'.differentiableAt (by simp))]
  rfl

theorem time_act {b : ι → E → F} {g : ι → E → F →L[ℝ] G} {v q : ι → ℝ}
    (hg : JetBound n x (fun _ => 1) g) (hb : JetBound n x w b) (d : E)
    (hdg : JetBound n x v (fun i z => fderiv ℝ (g i) z d))
    (hdb : JetBound n x q (fun i z => fderiv ℝ (b i) z d))
    {C : ℝ} (hc : 0 ≤ C) (hC : ∀ i, v i * w i ≤ C * q i) :
    JetBound n x q (fun i z => fderiv ℝ (fun y => g i y (b i y)) z d) := by
  have hh := ((hdg.apply hb).change_weight hdb.nonneg hc hC).add (hg.act hdb)
  refine hh.congr fun i => ?_
  filter_upwards [((hg.smooth i).of_le (finite 1)).eventually (by simp),
    ((hb.smooth i).of_le (finite 1)).eventually (by simp)] with z h₁ h₂
  rw [fderiv_clm_apply (h₁.differentiableAt (by simp)) (h₂.differentiableAt (by simp))]
  simp [add_comm]

end JetBound
end Curvature.Graph
