import Curvature.Sharp.Frame.Gradient.Read
import Curvature.Sharp.Frame.Endpoint
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# The frame equation for weak derivatives

Choose one subsequence giving pointwise convergence almost
everywhere for the values and both derivatives. At each such
point the connection coefficient is a continuous linear map,
so the test identity passes to the limit without imposing any
additional global bound on a derivative of the coefficients.
-/

open Filter MeasureTheory Set Module Bundle Manifold
open scoped ENNReal ContDiff Topology InnerProductSpace Real Bundle Manifold
noncomputable section

namespace Curvature.Sharp.Frame
open Sobolev (L2Class axis)
open Heat.Plane (Comparable)

attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 750000
namespace Leaf
variable {K : ℝ} (L : Leaf K)
variable {r : ℕ}
open Sobolev (Complexified)
open Sobolev.Complexified (embed ofPair)

open Sobolev (Hs Gradient HasWeakGradient)

private theorem simultaneous {A D W : Type*} [NormedAddCommGroup A] [NormedAddCommGroup D]
    [NormedAddCommGroup W] {μ : Measure X} (he : ∀ {p : X → Prop},
      (∀ᵐ x ∂μ, p x) → (∀ᵐ x ∂volume, p x))
    {f : ℕ → L2Class 2 A} {d : ℕ → L2Class 2 D} {w : ℕ → Lp W 2 μ}
    {f₀ : L2Class 2 A} {d₀ : L2Class 2 D} {w₀ : Lp W 2 μ}
    (hf : Tendsto f atTop (𝓝 f₀)) (hd : Tendsto d atTop (𝓝 d₀)) (hw : Tendsto w atTop (𝓝 w₀)) :
    ∃ k : ℕ → ℕ, ∀ᵐ x ∂volume,
      Tendsto (fun n => f (k n) x) atTop (𝓝 (f₀ x)) ∧
      Tendsto (fun n => d (k n) x) atTop (𝓝 (d₀ x)) ∧
      Tendsto (fun n => w (k n) x) atTop (𝓝 (w₀ x)) := by
  obtain ⟨i,hi,h₁⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  obtain ⟨j,hj,h₂⟩ := (tendstoInMeasure_of_tendsto_Lp (hd.comp hi.tendsto_atTop)).exists_seq_tendsto_ae
  obtain ⟨k,hk,h₃⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((hw.comp hi.tendsto_atTop).comp hj.tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨fun n => i (j (k n)),?_⟩
  filter_upwards [h₁,h₂,he h₃] with x hf' hd' hw'
  exact ⟨(hf'.comp hj.tendsto_atTop).comp hk.tendsto_atTop,hd'.comp hk.tendsto_atTop,hw'⟩

def weakGradient (u : L.Space r) : L2Class 2 (Gradient 2 (ListSpace r)) :=
  Physical.grad (L.read₁ r u)

theorem is_weakGradient (u : L.Space r) :
    HasWeakGradient ⊤ (L.read r (L.include₁ r u)) (L.weakGradient u) := by
  rw [← L.read₁_apply]
  exact Physical.weak _

private theorem pass {A W : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup W] {μ : Measure X}
    (hμ : ∀ {p : X → Prop}, (∀ᵐ x ∂μ, p x) → (∀ᵐ x ∂volume, p x))
    (D : X → Fin 2 → W → A) (C : X → Fin 2 → A → A)
    (hD : ∀ x i, Continuous (D x i)) (hC : ∀ x i, Continuous (C x i))
    {f : ℕ → L2Class 2 A} {d : ℕ → L2Class 2 (Gradient 2 A)} {w : ℕ → Lp W 2 μ}
    {f₀ : L2Class 2 A} {d₀ : L2Class 2 (Gradient 2 A)} {w₀ : Lp W 2 μ}
    (hf : Tendsto f atTop (𝓝 f₀)) (hd : Tendsto d atTop (𝓝 d₀)) (hw : Tendsto w atTop (𝓝 w₀))
    (hh : ∀ n, ∀ᵐ x ∂volume, ∀ i, d n x i = D x i (w n x) + C x i (f n x)) :
    ∀ᵐ x ∂volume, ∀ i, d₀ x i = D x i (w₀ x) + C x i (f₀ x) := by
  obtain ⟨k,hk⟩ := simultaneous hμ hf hd hw
  filter_upwards [hk,ae_all_iff.mpr hh] with x hx he
  intro i
  have hp := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 2 => A) i).continuous
  exact tendsto_nhds_unique ((hp.tendsto _).comp hx.2.1)
    (((((hD x i).tendsto _).comp hx.2.2).add (((hC x i).tendsto _).comp hx.1)).congr
      (fun n => (he (k n) i).symm))

private theorem approximate_value (u : L.Space r) (f : ℕ → Test r)
    (hf : Tendsto (fun n => L.lift (f n)) atTop (𝓝 u)) :
    Tendsto (fun n => L.euclidean (f n)) atTop (𝓝 (L.read₁ r u)) :=
  (((L.read₁ r).continuous.tendsto u).comp hf).congr (fun n => L.read₁_lift r (f n))

private theorem approximate_gradient (u : L.Space r) (f : ℕ → Test r)
    (hf : Tendsto (fun n => L.lift (f n)) atTop (𝓝 u)) :
    Tendsto (fun n => (L.gradient₁ r (L.lift (f n))).val) atTop (𝓝 (L.gradient₁ r u).val) :=
  tendsto_subtype_rng.mp (((L.gradient₁ r).continuous.tendsto _).comp hf)

private theorem pass_read (f : ℕ → Test r) (v : Hs.realSpace 1 2 (ListSpace r))
    (w : L.Covectors r) (ht : Tendsto (fun n => L.euclidean (f n)) atTop (𝓝 v))
    (hw : Tendsto (fun n => (L.gradient₁ r (L.lift (f n))).val) atTop (𝓝 w.val)) :
    ∀ᵐ x ∂volume, ∀ i, Physical.grad v x i = L.coord w x i +
      L.correction x (axis i) (Hs.realPhysical zero_le_one v x) := by
  have hv := ((Hs.realPhysical zero_le_one).continuous.tendsto _).comp ht
  have hd := (Physical.continuous_grad.tendsto _).comp ht
  have hc : ∀ x i, Continuous (fun v => L.coefficients r x v (axis i)) :=
    fun x _ => (L.coefficients r x).continuous.clm_apply continuous_const
  have h := pass (μ := L.P.μ) (A := ListSpace r) (W := L.Raw r) (fun {_} => L.P.ae_iff.mp)
    (L.decode r) (fun x i v => L.coefficients r x v (axis i)) (L.decode_continuous r)
    hc hv hd hw (fun n => L.gradient_test (f n))
  exact h

set_option maxHeartbeats 1200000 in
theorem gradient_limit (u : L.Space r) :
    ∀ᵐ x ∂volume, ∀ i, L.weakGradient u x i = L.coord (L.gradient₁ r u) x i +
      L.correction x (axis i) (L.read r (L.include₁ r u) x) := by
  obtain ⟨f,hf⟩ := L.approximate u
  have he := L.pass_read f (L.read₁ r u) (L.gradient₁ r u) (L.approximate_value u f hf)
    (L.approximate_gradient u f hf)
  rw [L.read₁_apply] at he
  exact he

theorem component_weak (u : L.Space r) :
    ∀ᵐ x ∂volume, ∀ i (w : Word r), L.weakGradient u x i w =
      L.coord (L.gradient₁ r u) x i w +
        ∑ k, ∑ j, L.P.g x (frameGradient L.P L.e x (axis i) (w k)) (L.e x j) *
          L.read r (L.include₁ r u) x (Function.update w k j) := by
  filter_upwards [L.gradient_limit u] with x hx
  intro i w
  refine (congrArg (fun z : ListSpace r => z w) (hx i)).trans ?_
  exact congrArg (L.coord (L.gradient₁ r u) x i w + ·)
    (Slot.action_apply (L.omega x (axis i)) (L.read r (L.include₁ r u) x) w)

end Leaf
end Curvature.Sharp.Frame
