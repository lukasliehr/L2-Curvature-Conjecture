import Curvature.Initial.CauchyRows.Coefficients

/-!
# The order-two coefficient domain

For `st:fd091-1:rows` and `st:fd091-1:energy`, the intersection
is the radius graph in the two different coefficient norms.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ContDiff
noncomputable section

namespace Curvature.Initial.CauchyRows
open Angular (Space)
open FIO (Scalar H X₁)

def merge : WithLp 1 (X × DotX₂) ≃L[ℂ] FIO.Graph :=
  ((WithLp.prodContinuousLinearEquiv 1 ℂ X DotX₂).trans
    (scale.prodCongr square.toContinuousLinearEquiv)).trans
      (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm

def X₂ := X₁.comap merge.toLinearMap

def first : X₂ ≃L[ℂ] X₁ := merge.ofSubmodule' X₁

theorem graph_closed : IsClosed (X₂ : Set (WithLp 1 (X × DotX₂))) :=
  FIO.graph_closed.preimage merge.continuous

instance complete : CompleteSpace X₂ := graph_closed.isComplete.completeSpace_coe

def value : X₂ →L[ℂ] X := (WithLp.fstL 1 ℂ X DotX₂).comp X₂.subtypeL

def power : X₂ →L[ℂ] DotX₂ := (WithLp.sndL 1 ℂ X DotX₂).comp X₂.subtypeL

theorem first_value (u : X₂) : FIO.value (first u) = scale (value u) := rfl
theorem first_radius (u : X₂) : FIO.radius (first u) = square (power u) := rfl

theorem value_injective : Function.Injective value := by
  intro u v he
  apply first.injective
  apply FIO.value_injective
  rw [first_value,first_value,he]

theorem norm_graph (u : X₂) : ‖u‖ = ‖value u‖ + ‖power u‖ := WithLp.prod_norm_eq_of_L1 u.val

theorem norm_two (u : X₂) : ‖u‖ = ‖value u‖ + ‖FIO.radius (first u)‖ := by
  rw [first_radius,square.norm_map,norm_graph]

theorem square_recover (u : X₂) (i : Fin 2) :
    ⇑(square (power u) i) =ᵐ[volume] fun ξ => ‖ξ‖^2 • rep (value u) i ξ := by
  have he := FIO.radius_ae (first u) i
  rw [first_value,first_radius] at he
  filter_upwards [he,rep_recover (value u) i] with ξ h₁ h₂
  rw [h₁,h₂,smul_smul,sq]

theorem same_rep (u : X₂) (i : Fin 2) :
    rep₂ (power u) i =ᵐ[volume] rep (value u) i :=
  (represents₂ _ _).mpr (square_recover u) i

theorem intersection (x : X) (y : DotX₂) :
    (∃ u : X₂, value u = x ∧ power u = y) ↔ ∀ i, rep₂ y i =ᵐ[volume] rep x i := by
  constructor
  · rintro ⟨u,rfl,rfl⟩
    exact same_rep u
  intro h
  have hr : FIO.Radius (scale x) (square y) := by
    intro i
    filter_upwards [(represents₂ y _).mp h i,rep_recover x i] with ξ h₁ h₂
    rw [h₁,h₂,smul_smul,sq]
  exact ⟨⟨WithLp.toLp 1 (x,y),hr⟩,rfl,rfl⟩

theorem order_iff (x : X) : x ∈ Set.range value ↔ scale x ∈ Set.range FIO.value := by
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨first u,first_value u⟩
  rintro ⟨v,hv⟩
  exact ⟨first.symm v,scale.injective (by rw [← first_value,first.apply_symm_apply,hv])⟩

theorem order_iff_mem (x : X) :
    x ∈ Set.range value ↔ ∀ i, MemLp (fun ξ => ‖ξ‖^2 • rep x i ξ) 2 volume := by
  constructor
  · rintro ⟨u,rfl⟩ i
    exact (Lp.memLp _).ae_eq (square_recover u i)
  intro h
  obtain ⟨y,hy,_⟩ := of_rep₂ h
  obtain ⟨u,hu,_⟩ := (intersection x y).mpr hy
  exact ⟨u,hu⟩

theorem joint_ae (u : X₂) (i : Fin 2) :
    ⇑(FIO.Spectral.joint (first u) i) =ᵐ[volume]
      fun ξ => ((1 + ‖ξ‖) * ‖ξ‖) • rep (value u) i ξ := by
  have he := FIO.Spectral.joint_ae (first u) i
  rw [first_value] at he
  filter_upwards [he,rep_recover (value u) i] with ξ h₁ h₂
  rw [h₁,h₂,smul_smul]

theorem joint_comparison (u : X₂) :
    ‖FIO.Spectral.joint (first u)‖ ≤ ‖u‖ ∧
    ‖u‖ ≤ (√2 + 1) * ‖FIO.Spectral.joint (first u)‖ := by
  simp only [norm_two u,add_mul (√2) (1:ℝ),one_mul]
  have hl := FIO.Spectral.value_le (first u)
  have he := (FIO.Spectral.graph_comparison (first u)).1
  rw [first_value] at hl he
  exact ⟨he.trans (add_le_add (scale_le _) le_rfl),
    add_le_add ((le_scale _).trans (mul_le_mul_of_nonneg_left hl (by positivity)))
      (FIO.Spectral.radius_le _)⟩

end Curvature.Initial.CauchyRows
