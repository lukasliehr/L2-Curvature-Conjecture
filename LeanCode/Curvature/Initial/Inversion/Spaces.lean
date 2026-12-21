import Curvature.Initial.Inversion.Classes
import Curvature.FIO.Coupled

/-!
# Norms of the initial data spaces

Definition 67.1 (`st:initial-inversion:setting`), part (4).
The two signs use the Euclidean square sum. At first order the
value and derivative terms use the sum norm on a product. Embed
the two earlier Hilbert spaces as graphs to distinguish the
two norm conventions while preserving their underlying elements.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Initial.Inversion
open FIO (Scalar)
open FIO.Homogeneous (Dot First includeH1 includeH1_value)
open Sobolev (Hs L2Class Domain)
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

open FIO (Pair)
open Sobolev.Homogeneous (Gradients)
open FIO.Homogeneous (gradient)

abbrev X₀ := FIO.H
abbrev Y₀ := FIO.G

def source : FIO.X₁ →ₗ[ℂ] WithLp 1 (X₀ × X₀) where
  toFun x := WithLp.toLp 1 (FIO.value x, FIO.radius x)
  map_add' x y := by
    apply WithLp.ofLp_injective 1
    exact Prod.ext (map_add FIO.value x y) (map_add FIO.radius x y)
  map_smul' c x := by
    apply WithLp.ofLp_injective 1
    exact Prod.ext (map_smul FIO.value c x) (map_smul FIO.radius c x)

theorem source_injective : Function.Injective source :=
  fun _ _ h => FIO.value_injective (congrArg (fun z : WithLp 1 (X₀ × X₀) => z.fst) h)

def X₁ := LinearMap.range source

def sourceEquiv : FIO.X₁ ≃ₗ[ℂ] X₁ := LinearEquiv.ofInjective source source_injective

theorem source_norm (x : FIO.X₁) :
    ‖sourceEquiv x‖ = ‖FIO.value x‖ + ‖FIO.radius x‖ :=
  WithLp.prod_norm_eq_of_L1 (source x)

theorem source_domain (u : X₀) :
    (∃ h : X₁, h.val.fst = u) ↔ ∀ i, MemLp (fun ξ => ‖ξ‖ • u i ξ) 2 := by
  rw [← FIO.domain_iff]
  constructor
  · rintro ⟨⟨_,x,rfl⟩,hx⟩
    exact ⟨x,hx⟩
  rintro ⟨x,rfl⟩
  exact ⟨sourceEquiv x,rfl⟩

def values : FIO.H₁ →ₗ[ℂ] Y₀ where
  toFun y := WithLp.toLp 2 fun i => Hs.physical zero_le_one (y i)
  map_add' x y := PiLp.ext fun i => map_add (Hs.physical zero_le_one) (x i) (y i)
  map_smul' c y := PiLp.ext fun i => map_smul (Hs.physical zero_le_one) c (y i)

def derivatives : FIO.H₁ →ₗ[ℂ] Pair (Gradients ℂ) where
  toFun y := WithLp.toLp 2 fun i => gradient (Classes.energy (y i))
  map_add' x y := PiLp.ext fun i => map_add (gradient.toLinearMap.comp Classes.energy) (x i) (y i)
  map_smul' c y := PiLp.ext fun i => map_smul (gradient.toLinearMap.comp Classes.energy) c (y i)

theorem weak (y : FIO.H₁) (i : Fin 2) :
    Sobolev.HasWeakGradient ⊤ (values y i) (derivatives y i) := by
  have he : ⇑(Classes.energy (y i)).value =ᵐ[volume] ⇑(values y i) := includeH1_value (y i)
  exact ⟨((Lp.memLp (values y i)).locallyIntegrable (by norm_num)).locallyIntegrableOn _,
    fun j => ((Classes.energy (y i)).weak.2 j).congr (ae_restrict_of_ae he) EventuallyEq.rfl⟩

theorem derivatives_sq (y : FIO.H₁) :
    ‖derivatives y‖^2 = ∑ i, ∑ j, ‖FIO.Homogeneous.component j (Classes.energy (y i))‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun _ _ => FIO.Homogeneous.norm_sq _

def target : FIO.H₁ →ₗ[ℂ] WithLp 1 (Y₀ × Pair (Gradients ℂ)) where
  toFun y := WithLp.toLp 1 (values y,derivatives y)
  map_add' x y := by
    apply WithLp.ofLp_injective 1
    exact Prod.ext (map_add values x y) (map_add derivatives x y)
  map_smul' c x := by
    apply WithLp.ofLp_injective 1
    exact Prod.ext (map_smul values c x) (map_smul derivatives c x)

theorem target_injective : Function.Injective target := by
  intro x y he
  apply PiLp.ext
  intro i
  exact Hs.physical_injective zero_le_one (congrArg (fun z => z.fst i) he)

def Y₁ := LinearMap.range target

def targetEquiv : FIO.H₁ ≃ₗ[ℂ] Y₁ := LinearEquiv.ofInjective target target_injective

theorem target_norm (y : FIO.H₁) :
    ‖targetEquiv y‖ = ‖values y‖ + ‖derivatives y‖ :=
  WithLp.prod_norm_eq_of_L1 (target y)

theorem target_sq (y : FIO.H₁) :
    ‖y‖^2 = ‖values y‖^2 + ‖derivatives y‖^2 := by
  simp only [PiLp.norm_sq_eq_of_L2,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    Hs.norm_one_sq (u := y i) (g := derivatives y i) (weak y i)

end Curvature.Initial.Inversion
