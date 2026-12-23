import Curvature.Optical.Planar.LeafSlices
import Curvature.Optical.Planar.Scalarization
import Curvature.Sharp.Frame.Field

/-!
# The spatial derivative of a component list on one leaf

Step 1 of `st:planar:components`. For a field in the leaf graph the weak
derivative of its component list is the list of the covariant gradient plus
the connection term of the frame. The scalarization estimate bounds it in
the coordinate measure by the fibre norms of the gradient and the field.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Planar.Components

open Sharp (X)
open Sharp.Frame
open Sobolev (axis Gradient HasWeakDeriv Complexified)
open Sobolev.Complexified (embed)
open LeafSlices (InGraph)

attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 750000

variable {K : ℝ} (L : Leaf K) {r p q : ℕ}

/-- The component formula for the derivative of the list of `F`, with `W` in
place of the covariant gradient. -/
def leafRows (F : X → Tensor X p q) (W : X → Tensor X p (q+1)) (x : X) :
    Gradient 2 (ListSpace (p+q)) :=
  WithLp.toLp 2 fun i => L.list (slot W i) x + L.correction x (axis i) (L.list F x)

private theorem coord_read (z : L.Covectors r) {x : X} {g : Fin 2 → ListSpace r}
    (h : (L.bundle r).covectorRep L.P z.val x = fun i => embed (g i)) (i : Fin 2) :
    L.coord z x i = g i :=
  (congrArg (fun y : Fin 2 → Complexified (ListSpace r) =>
    Complexified.realPart (ListSpace r) (y i)) h).trans (Complexified.realPart_embed _)

private theorem raw_norm (z : L.Covectors r) (x : X) :
    ‖z.val x‖ = ‖L.P.orthogonal x ((L.bundle r).Fibre x)
      ((L.bundle r).covectorRep L.P z.val x)‖ := by
  refine Eq.trans ?_ ((L.bundle r).form_encode_norm L.P ((L.bundle r).covectorRep L.P z.val) x)
  exact congrArg norm
    (congrFun (((L.bundle r).formCoords L.P).encode_representative z.val) x).symm

private theorem raw_length (z : L.Covectors (p+q)) {W : X → Tensor X p (q+1)} {x : X}
    (h : (L.bundle (p+q)).covectorRep L.P z.val x = fun i => embed (L.list (slot W i) x)) :
    ‖z.val x‖ = Tensor.metricNorm (L.flat x) (W x) := by
  have he : (L.bundle (p+q)).covectorRep L.P z.val x = L.formRows W x :=
    h.trans (funext fun i => (L.formRows_apply W x i).symm)
  rw [raw_norm,he,L.formRows_norm]

private theorem lift_bound {a b c : ℝ≥0∞} {C : ℝ} (hC : 0 ≤ C) (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (hc : c ≠ ⊤) (h : a.toReal ≤ C * (b.toReal + c.toReal)) :
    a ≤ ENNReal.ofReal C * (b + c) := by
  rw [← ENNReal.toReal_add hb hc] at h
  rw [← ENNReal.ofReal_toReal ha]
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  rw [ENNReal.ofReal_mul hC,ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨hb,hc⟩)]

private theorem finite_dx {V : Type*} [NormedAddCommGroup V] (u : Lp V 2 L.P.μ) :
    eLpNorm (⇑u) 2 volume ≠ ⊤ :=
  ((leaf_two L.P (⇑u)).2.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp u).2)).ne

variable {F : X → Tensor X p q} {W : X → Tensor X p (q+1)}

private theorem rows_ae {v : L.Space (p+q)}
    (hv : ⇑(L.read (p+q) (L.include₁ (p+q) v)) =ᵐ[volume] L.list F)
    (hd : ∀ᵐ x ∂volume, (L.bundle (p+q)).covectorRep L.P (L.gradient₁ (p+q) v).val x =
      fun i => embed (L.list (slot W i) x)) :
    ⇑(L.weakGradient v) =ᵐ[volume] leafRows L F W := by
  filter_upwards [L.gradient_limit v,hv,hd] with x h₁ h₂ h₃
  apply PiLp.ext
  intro i
  rw [h₁ i,coord_read L _ h₃ i,h₂]
  rfl

private theorem length_ae {v : L.Space (p+q)}
    (hd : ∀ᵐ x ∂volume, (L.bundle (p+q)).covectorRep L.P (L.gradient₁ (p+q) v).val x =
      fun i => embed (L.list (slot W i) x)) :
    eLpNorm (⇑(L.gradient₁ (p+q) v).val) 2 volume =
      eLpNorm (fun x => Tensor.metricNorm (L.flat x) (W x)) 2 volume := by
  refine eLpNorm_congr_norm_ae ?_
  filter_upwards [hd] with x hx
  exact (raw_length L _ hx).trans (Real.norm_of_nonneg (Real.sqrt_nonneg _)).symm

private theorem forward_bound (v : L.Space r) :
    eLpNorm (⇑(L.weakGradient v)) 2 volume ≤ ENNReal.ofReal (firstCost K r) *
      (eLpNorm (⇑(L.gradient₁ r v).val) 2 volume + eLpNorm (⇑(L.include₁ r v)) 2 volume) := by
  have hn := Scalarization.forward L v
  rw [Lp.norm_def] at hn
  exact lift_bound (firstCost_pos L.P.pos _).le (Lp.eLpNorm_ne_top _) (finite_dx L _)
    (finite_dx L _) hn

/-- The weak derivative and its bound for a field in the graph of the leaf. -/
theorem leaf_rows (h : InGraph L F W) :
    (∀ i, HasWeakDeriv volume ⊤ [axis i] (L.list F) (fun x => leafRows L F W x i)) ∧
    eLpNorm (leafRows L F W) 2 volume ≤ ENNReal.ofReal (firstCost K (p+q)) *
      (eLpNorm (fun x => Tensor.metricNorm (L.flat x) (W x)) 2 volume +
        eLpNorm (L.list F) 2 volume) := by
  obtain ⟨v,hv,hd⟩ := h
  have hv₀ : ⇑(L.include₁ (p+q) v) =ᵐ[volume] L.list F := L.P.volume_ac.ae_le hv
  have hv' : ⇑(L.read (p+q) (L.include₁ (p+q) v)) =ᵐ[volume] L.list F :=
    (L.read_ae (p+q) (L.include₁ (p+q) v)).trans hv₀
  have hd' := L.P.ae_iff.mp hd
  have hg := rows_ae L hv' hd'
  constructor
  · intro i
    exact ((L.is_weakGradient v).2 i).congr (ae_restrict_of_ae hv')
      (ae_restrict_of_ae (hg.mono fun x hx =>
        congrArg (fun z : Gradient 2 (ListSpace (p+q)) => z i) hx))
  · rw [← eLpNorm_congr_ae hg,← length_ae L hd',← eLpNorm_congr_ae hv₀]
    exact forward_bound L v

end Curvature.Optical.Planar.Components
