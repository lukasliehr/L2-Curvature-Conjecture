import Curvature.Initial.ForcedStrip.FirstNormal.Half.Product

/-!
# Weak products on individual graph leaves

Lemma 49.16 (`st:initial-angular:r-forcing`). Use the given distributional
contraction on the precise horizontal classes of the actual smooth fields.
In the vector case this contracts the two upper slots with g, including
when the second factor is measured at order minus one half.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open Continuity (times)
open Norms (leafH componentsH components)
open Phase (coordinate)
open LapseMultipliers (scalar scalarSlot vector vectorIndex)
open RicciCoordinates (form Mat)

set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false

variable {F : Phase} {w : Sphere} {s : ℝ} {a b : ℕ} {ρ : ℝ}
    {τ : Types} {CL ε : ℝ} {g k : Field}

theorem scalar_components (F : Phase) (w : Sphere) (s ρ : ℝ) (f : Ambient → ℝ) :
    componentsH F w s ρ (components (scalar ∘ f)) = leafH F w s ρ f := by
  rw [componentsH,Fintype.sum_subsingleton _ scalarSlot]
  rfl

theorem vector_components (F : Phase) (w : Sphere) (s ρ : ℝ) (V : Ambient → Ambient) :
    componentsH F w s ρ (components (vector ∘ V)) = componentsH F w s ρ (coordinate V) :=
  vectorIndex.sum_comp (fun j => leafH F w s ρ (coordinate V j))

theorem dot_scalar (G : Mat 3) (u v : ℝ) :
    Leaf.dot G (fun i => (scalar u i : ℂ)) (fun j => (scalar v j : ℂ)) = ((u*v : ℝ) : ℂ) := by
  simp [Leaf.dot,Leaf.pairing,Norms.matrix_apply,Fintype.sum_subsingleton _ scalarSlot,scalar]

theorem dot_vector (G : Mat 3) (u v : Ambient) :
    Leaf.dot G (fun i => (vector u i : ℂ)) (fun j => (vector v j : ℂ)) =
      (form G u v : ℂ) := by
  rw [Leaf.dot,← vectorIndex.symm.sum_comp,RicciCoordinates.form_apply,Finset.sum_comm]
  simp only [← vectorIndex.symm.sum_comp,Finset.sum_mul,Complex.ofReal_sum,Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Leaf.pairing,Norms.matrix_apply,vectorIndex,vector,mul_assoc]

private theorem chart {u : Ambient → AmbientTensor a b} (hu : Regular (F.S w) u)
    (hs : s ∈ times 2) (hf : componentsH F w s ρ (components u) < ⊤) :
    ∃ U : Leaf.Row (Slot a b) ρ,
      Leaf.Charts (fun i y => (u (F.X w (s,y)) i : ℂ)) U := by
  obtain ⟨U,hU⟩ := Leaf.finite_iff.mp hf
  refine ⟨U,fun i => ?_,hU⟩
  exact ((hu.post (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).post
    Complex.ofRealCLM.contDiff).smooth.comp_contDiff (F.chart w hs).1
      (fun _ => F.mem w ⟨hs,trivial⟩)

theorem weak_pair (H : Datum τ CL ε g k F) (hs : s ∈ times 2) (ht : (a,b) ∈ τ.members)
    {u v : Ambient → AmbientTensor a b} (hu : Regular (F.S w) u) (hv : Regular (F.S w) v)
    (hU : componentsH F w s (1/2) (components u) < ⊤)
    (hV : componentsH F w s (-1/2) (components v) < ⊤)
    (f : Ambient → ℝ) (he : ∀ x ∈ F.P w s,
      Leaf.dot (g x) (fun i => (u x i : ℂ)) (fun j => (v x j : ℂ)) = (f x : ℂ)) :
    leafH F w s (-3/2) f ≤ ENNReal.ofReal CL *
      componentsH F w s (1/2) (components u) * componentsH F w s (-1/2) (components v) := by
  obtain ⟨A⟩ := H.calculus.leaf.paired w s hs ht
  obtain ⟨U,hU'⟩ := chart hu hs hU
  obtain ⟨V,hV'⟩ := chart hv hs hV
  refine le_trans (le_of_eq ?_) (A.smooth_estimate hU' hV')
  apply congrArg (Norms.size (-3/2))
  funext y
  have hh : (s,y) ∈ Continuity.box 2 := ⟨hs,trivial⟩
  exact (he _ ⟨F.mem w hh,F.u_X w hh⟩).symm

theorem weak_scalar (H : Datum τ CL ε g k F) (hs : s ∈ times 2)
    {u v : Ambient → ℝ} (hu : Regular (F.S w) u) (hv : Regular (F.S w) v)
    (hU : leafH F w s (1/2) u < ⊤) (hV : leafH F w s (-1/2) v < ⊤) :
    leafH F w s (-3/2) (u * v) ≤
      ENNReal.ofReal CL * leafH F w s (1/2) u * leafH F w s (-1/2) v := by
  rw [← scalar_components F w s (1/2),← scalar_components F w s (-1/2)]
  exact weak_pair H hs τ.scalar (hu.post scalar.contDiff) (hv.post scalar.contDiff)
    ((scalar_components ..).trans_lt hU) ((scalar_components ..).trans_lt hV)
    _ (fun _ _ => dot_scalar _ _ _)

theorem weak_vector (H : Datum τ CL ε g k F) (hs : s ∈ times 2)
    {u v : Ambient → Ambient} (hu : Regular (F.S w) u) (hv : Regular (F.S w) v)
    (hU : componentsH F w s (1/2) (coordinate u) < ⊤)
    (hV : componentsH F w s (-1/2) (coordinate v) < ⊤) :
    leafH F w s (-3/2) (fun x => form (g x) (u x) (v x)) ≤ ENNReal.ofReal CL *
      componentsH F w s (1/2) (coordinate u) * componentsH F w s (-1/2) (coordinate v) := by
  rw [← vector_components,← vector_components F w s (-1/2)]
  exact weak_pair H hs τ.vector (hu.post vector.contDiff) (hv.post vector.contDiff)
    ((vector_components ..).trans_lt hU) ((vector_components ..).trans_lt hV)
    _ (fun _ _ => dot_vector _ _ _)

end Curvature.Initial.ForcedStrip.Forcing
