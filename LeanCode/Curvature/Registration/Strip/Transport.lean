import Curvature.Registration.Strip.Embedding
import Curvature.Registration.StripData

/-!
# Transport on the two full physical leaves

For Lemma 125.11 (`st:fd188-1:strip`) use the same height and
embedding for both flow inclusions. The normal displacement is
estimated in the Cartesian labels of the reference product.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.StripPlacement
open Harmonic (X)
open Temporal (Leaf Model)
open Extension.Classical (Choices Setup ReferenceData)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
variable {K v₀ η : ℝ} {W : StripWindow K v₀} {p : FamilyParameters}
    {B : SignedWitness true p.M η} {q : W.Original W.b} {ψ : StripCap W B.R}
    (Z : StripPlacement W p B q ψ) {x : X}

theorem init_time (hx : ‖x‖ < p.R₂) : W.clock (Z.L.P (Z.params.b₀,x)) = W.past.val :=
  (Z.L.time (Z.start hx)).trans Z.bottom

def initial (x : X) : W.Slice W.past :=
  if hx : ‖x‖ < p.R₂ then ⟨_,Z.init_time hx⟩
  else W.lower.symm ((W.transport W.a W.b).symm q)

def pa (x : X) := W.lower (Z.initial x)

theorem initial_apply (hx : ‖x‖ < p.R₂) : (Z.initial x).val = Z.L.P (W.past.val,x) := by
  rw [initial,dif_pos hx]
  exact congrArg (fun s => Z.L.P (s,x)) Z.bottom

theorem past (hx : ‖x‖ < p.R₂) : (Z.pa x).val = (Z.embedding.graphMap x).val := by
  change (W.lower (Z.initial x)).val = (Z.Φ (Z.h x,x)).val
  rw [Z.on_graph hx,StripWindow.lower,W.full_apply,Z.initial_apply hx,Z.bottom]
  rfl

theorem displacement (hx : ‖x‖ < p.RV) : ∃ y : X, ‖y‖ < p.R₂ ∧
    W.transport W.a W.b (Z.pa x) = ψ.symm (B.R.ι y) ∧ ‖y-x‖ ≤ p.C₀ * W.d := by
  have hx' := hx.trans p.radii.2.2.2.2.1
  have hi : W.past ≤ W.cap := neg_nonpos.mpr W.d_pos.le
  have hr : ‖x‖ < Z.params.r₀ W.past.val := by
    have hh := hx'.trans Z.retained
    rw [Z.bottom] at hh
    exact hh
  obtain ⟨y,_,he,hb⟩ :=
    Z.L.forward_point W.past W.cap hi hr (Z.initial x) (Z.initial_apply hx')
  change ‖y-x‖ ≤ p.N₀ * |0 - -W.d| at hb
  rw [zero_sub,neg_neg,abs_of_pos W.d_pos] at hb
  have hy : ‖y‖ < p.R₂ := by
    have H := (p.transport_bounds W.d_pos Z.short).2.2.2.1
    have H' := norm_add_le (y-x) x
    rw [sub_add_cancel] at H'
    linarith
  refine ⟨y,hy,?_,hb.trans (mul_le_mul_of_nonneg_right ?_ W.d_pos.le)⟩
  · have H : (W.physical p Z.size.1).leafFlow W.past W.cap (Z.initial x) =
        Z.data.capInverse y :=
      Subtype.ext (he.trans (Z.L.cap_inverse _ (hy.trans Z.top_radius)))
    rw [pa,← W.terminal_flow p Z.size.1,H,Z.cap_value hy]
  · unfold FamilyParameters.N₀ FamilyParameters.C₀
    linarith [Real.sqrt_nonneg p.A]

theorem backward (hx : ‖x‖ < p.Rin) :
    ∃ y : X, ‖y‖ < p.R₁ ∧ W.transport W.a W.b (Z.pa y) = ψ.symm (B.R.ι x) := by
  obtain ⟨_,_,hr,_,h₁⟩ := p.transport_bounds W.d_pos Z.short
  have h : p.Rin + (Z.params.C₁ + Z.params.Cb)*|Z.params.b₀| < Z.params.R₀ := by
    rw [Z.bottom,abs_neg,abs_of_pos W.d_pos]
    exact hr
  obtain ⟨y,_,he,hb⟩ := Z.L.backward_point W.past h hx
  change ‖y-x‖ ≤ p.N₀ * |-W.d| at hb
  rw [abs_neg,abs_of_pos W.d_pos] at hb
  have hy : ‖y‖ < p.R₁ := by
    have H := norm_add_le (y-x) x
    rw [sub_add_cancel] at H
    linarith
  obtain ⟨_,ha,hb',hc,hd,_⟩ := p.radii
  have h₁' := hb'.trans (hc.trans hd)
  have he' : (W.physical p Z.size.1).leafFlow W.cap W.past (Z.data.capInverse x) =
      Z.initial y := Subtype.ext (he.trans (Z.initial_apply (hy.trans h₁')).symm)
  refine ⟨y,hy,?_⟩
  rw [pa,← W.terminal_flow p Z.size.1,← he']
  let F := (W.physical p Z.size.1).leafFlow W.past W.cap
  exact (congrArg W.upper (F.apply_symm_apply (Z.data.capInverse x))).trans
    (Z.cap_value (hx.trans (ha.trans h₁')))

theorem pullback : W.transport W.a W.b ⁻¹' ((ψ.symm ∘ B.R.ι) '' ball 0 p.Rin) ⊆
    Z.pa '' ball 0 p.R₁ := by
  rintro a ⟨x,hx,he⟩
  obtain ⟨y,hy,hh⟩ := Z.backward (mem_ball_zero_iff.mp hx)
  exact ⟨y,mem_ball_zero_iff.mpr hy,(W.transport W.a W.b).injective (hh.trans he)⟩

def toStrip {c : Choices} {s : Setup c} {D : ReferenceData s} (hD : B.For D) :
    StripData W p D B q ψ where
  size := Z.size
  short := Z.short
  witness := hD
  patch := Z.chart
  h := Z.h
  regular := Z.regular
  embedding := Z.embedding
  pa := Z.pa
  past := fun _ h => Z.past h
  terminal := fun _ h => Z.terminal h
  metric := fun _ h => Z.metric h
  tilt := fun _ h => Z.boost h
  slope := fun _ h => Z.slope h
  pullback := Z.pullback
  displacement := fun _ h => Z.displacement h

end Curvature.Registration.StripPlacement
