import Curvature.Optical.Negative.Bianchi.Jet
import Curvature.Optical.Negative.Bianchi.Fields

/-!
# The outgoing combination of the vacuum Bianchi identities

For `st:mainresultpres:retained-null:bianchi` expand the signed
trace in the basis T,e₁,e₂,V. The combination of the two null terms
is computed by bilinearity in the first two slots, then the cyclic
identity eliminates the derivative in direction B.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Bianchi

private theorem null_block {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : MultilinearMap ℝ (fun _ : Fin 5 => V) ℝ) (t v x y z : V) :
    Q ![t + v,t - v,x,y,z] + Q ![t - v,t + v,x,y,z] =
      2 * Q ![t,t,x,y,z] - 2 * Q ![v,v,x,y,z] := by
  let R : LinearMap.BilinForm ℝ V := by
    have hu (a b : V) : ![a,b,x,y,z] = Function.update ![0,b,x,y,z] (0 : Fin 5) a := by
      funext i; fin_cases i <;> rfl
    have hv (a b : V) : ![a,b,x,y,z] = Function.update ![a,0,x,y,z] (1 : Fin 5) b := by
      funext i; fin_cases i <;> rfl
    refine LinearMap.mk₂ ℝ (fun a b => Q ![a,b,x,y,z]) ?_ ?_ ?_ ?_
    · intro a b c; rw [hu, hu a, hu b, Q.map_update_add]
    · intro r a c; rw [hu, hu a, Q.map_update_smul]
    · intro a b c; rw [hv, hv a b, hv a c, Q.map_update_add]
    · intro r a b; rw [hv, hv a b, Q.map_update_smul]
  change R (t + v) (t - v) + R (t - v) (t + v) = 2 * R t t - 2 * R v v
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  ring

open NormalFoliation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    (f : Negative a O) {p : I × M}

local notation "A" => 𝓘(ℝ,ℝ × E)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 4096

theorem divergence (hp : p ∈ O) {e : Basis (Fin 2) ℝ (f.screen.fibre p).plane}
    (he : Observer.OrthoFrame (f.screen.fibre p).gamma e) (x : TangentSpace A p) :
    a.smooth.jet 1 p ![f.L p,f.B p,x,f.B p,f.L p] =
      (∑ i, a.smooth.jet 1 p ![(e i).val,(e i).val,x,f.B p,f.L p]) -
        (1/2 : ℝ) * a.smooth.jet 1 p ![x,f.L p,f.B p,f.B p,f.L p] := by
  letI := tangent_finite A p
  have hd : finrank ℝ (TangentSpace A p) = 4 := (tangent_finrank (I := A) p).trans f.dimension_four
  obtain ⟨b,hb,ht,hn,ha⟩ := Contraction.adapted (f.screen.validAt hp) he hd
  have h₀ : b 0 = a.T p := ht
  have h₃ : b 3 = f.V p := hn
  have h₁ : b 1 = (e 0).val := ha 0
  have h₂ : b 2 = (e 1).val := ha 1
  have h := a.smooth.vacuum_divergence_smooth f.isOpen (fun q _ => f.vacuum q) hp
    b x (f.B p) (f.L p)
  change (∑ i, ∑ j, (Matrix.of fun r s => (f.screen.fibre p).flat (b r) (b s))⁻¹ i j *
    a.smooth.jet 1 p ![b i,b j,x,f.B p,f.L p]) = 0 at h
  rw [Bel.inverse_gram_eq hb] at h
  simp only [WeylArray.lorentz, Matrix.diagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
  simp [Fin.sum_univ_four, WeylArray.sign, h₀, h₁, h₂, h₃] at h
  have hc := a.smooth.second_bianchi (p := p) (f.L p) (f.B p) x (f.B p) (f.L p)
  have hs : a.smooth.jet 1 p ![f.B p,x,f.L p,f.B p,f.L p] =
      -a.smooth.jet 1 p ![f.B p,f.L p,x,f.B p,f.L p] := by
    obtain ⟨_,hr⟩ := a.smooth.representative_spec p
    rw [a.smooth.jet_one, a.smooth.jet_one, hr.metric.curvatureD_swap_first hr.mem]
  rw [hs] at hc
  have hn : a.smooth.jet 1 p ![f.L p,f.B p,x,f.B p,f.L p] +
      a.smooth.jet 1 p ![f.B p,f.L p,x,f.B p,f.L p] =
      2 * a.smooth.jet 1 p ![a.T p,a.T p,x,f.B p,f.L p] -
      2 * a.smooth.jet 1 p ![f.V p,f.V p,x,f.B p,f.L p] :=
    null_block (a.smooth.jet 1 p).toMultilinearMap (a.T p) (f.V p) x (f.B p) (f.L p)
  rw [Fin.sum_univ_two]
  linarith only [h,hc,hn]

end Curvature.Optical.Bianchi
