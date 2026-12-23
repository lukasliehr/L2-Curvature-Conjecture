import Curvature.Geometry.IsometricPullbacks.Volume
import Curvature.Geometry.NormalLapse.Relabel
import Curvature.Optical.Lapse.Leaf.Norms
import Curvature.Strategy.Bootstrap.Assumptions
import Curvature.Strategy.Framed.Labels
import Curvature.Strategy.Small

/-!
# The framed product of a small slab and its bootstrap bounds

The last claims of `st:fm039-2:graph-connection-bounds` and `st:fm154-4:normal-data`. A global
chart of the initial leaf labels the normal lines of a maximal slab and gives a framed normal
product. The flow of the normal velocity preserves the leaf volumes, so the mixed norms of the
product are the ones of the slab. Thus (B1), (B3) and (B4) at the end time give the low bounds of
size `Mε`, for every choice of faces.
-/

open MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff
noncomputable section

namespace Curvature.Strategy.Slab

open Bel (ChartPoint)
open DivCurl (arrayNorm)
open Optical (Lapse.slab Lapse.Framed Lapse.NormalData)

universe u

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,Harmonic.X)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

variable (S : Slab.{u}) (Ψ : Harmonic.X ≃ₘ^∞⟮S₃,S₃⟯ S.Leaf S.zero)

/-- The normal coordinates `(t,x) ↦ X(t,Ψ x)` of a global chart of the initial leaf. -/
def coords (z : ℝ × Harmonic.X) : S.M := S.X (z.1,Ψ z.2)

theorem coords_product :
    NormalLapse.Product (V := Harmonic.X) A₄ S.g S.J S.t (S.coords Ψ) :=
  S.product.relabel Ψ

/-- The framed normal product of a slab in global labels. -/
def framed : Lapse.Framed S.τ := Optical.Lapse.Labels.framed (S.coords_product Ψ) S.setting

/-- The labels as a chart of the leaf at time u. -/
def labels (u : S.J) : Harmonic.X ≃ₘ^∞⟮S₃,S₃⟯ S.Leaf u := Ψ.trans (S.flow u)

theorem coords_labels (u : S.J) (x : Harmonic.X) :
    S.coords Ψ (u,x) = S.j u (S.labels Ψ u x) := rfl

theorem framed_metric (u : S.J) :
    inducedField S₃ S₃ (S.labels Ψ u) (S.h u) = (S.framed Ψ).leafMetric u := by
  funext x
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  have hj : MDifferentiableAt S₃ A₄ (S.j u) (S.labels Ψ u x) :=
    (S.maximal.slab.smooth u).mdifferentiableAt (by simp)
  have hl : MDifferentiableAt S₃ S₃ (S.labels Ψ u) x :=
    (S.labels Ψ u).contMDiff.mdifferentiableAt (by simp)
  have h : mfderiv S₃ A₄ (NormalLapse.leaf (S.coords Ψ) u) x =
      (mfderiv S₃ A₄ (S.j u) (S.labels Ψ u x)).comp (mfderiv S₃ S₃ (S.labels Ψ u) x) :=
    mfderiv_comp x hj hl
  have hg : (S.framed Ψ).leafMetric u x v w =
      S.g (S.coords Ψ (u,x)) (mfderiv S₃ A₄ (NormalLapse.leaf (S.coords Ψ) u) x v)
        (mfderiv S₃ A₄ (NormalLapse.leaf (S.coords Ψ) u) x w) := rfl
  rw [hg,h]
  rfl

/-- The labels carry the leaf measure of the product to the Riemannian measure of the leaf. -/
theorem framed_leaf (u : S.J) :
    MeasurePreserving (S.labels Ψ u) ((S.framed Ψ).leaf u) (S.μ u) := by
  rw [(S.framed Ψ).leaf_volume u.property]
  exact IsometricPullback.measure_preserving (S.labels Ψ u)
    ((S.framed Ψ).leaf_riemannian u.property) (S.riemannian u) (S.framed_metric Ψ u) b₃

theorem framed_slice (q : ℝ≥0∞) (f : S.M → ℝ) (u : S.J) :
    eLpNorm (fun x => f (S.coords Ψ (u,x))) q ((S.framed Ψ).leaf u) = S.slice q f u := by
  rw [S.slice_eq,← (S.framed_leaf Ψ u).map_eq]
  exact ((S.labels Ψ u).toHomeomorph.measurableEmbedding.eLpNorm_map_measure
    (f := S.labels Ψ u) (g := fun z : S.Leaf u => f z.val)).symm

variable {ι : Type*} [Fintype ι]

/-- The mixed norms of the product are the ones of the slab. -/
theorem framed_mixed {U : ι → S.M → ℝ} {V : ι → ChartPoint → ℝ}
    (h : ∀ a, ∀ z ∈ Lapse.slab S.τ, V a z = U a (S.coords Ψ z)) (p q : ℝ≥0∞) :
    (S.framed Ψ).mixed p q V = S.mixed (Ioo 0 S.τ) p q (S.len U) := by
  rw [S.mixed_open]
  refine eLpNorm_congr_ae ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun u hu => ?_))
  refine Eq.trans ?_ (S.framed_slice Ψ q (S.len U) ⟨u,hu⟩)
  refine congrArg (fun f => eLpNorm f q ((S.framed Ψ).leaf u)) (funext fun x => ?_)
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun a _ => by rw [h a (u,x) ⟨hu,mem_univ _⟩])

section Entries

variable {z : ChartPoint} (hz : z ∈ Lapse.slab S.τ)
include hz

theorem framed_conn (μ α β : Fin 4) :
    (S.framed Ψ).conn μ α β z = S.conn μ α β (S.coords Ψ z) :=
  Optical.Lapse.Labels.conn_push hz μ α β

/-- The entries of the curvature agree. In terms of (S3) this uses the pair symmetry. -/
theorem framed_R (a : Fin 4 × Fin 4 × Fin 4 × Fin 4) :
    (S.framed Ψ).R a z = S.R a (S.coords Ψ z) := Optical.Lapse.Labels.R_push hz a

omit hz in
theorem framed_D {φ : S.M → ℝ} (hφ : SmoothScalar A₄ φ) {f : ChartPoint → ℝ}
    (hf : ∀ y ∈ Lapse.slab S.τ, f y = φ (S.coords Ψ y)) (hz : z ∈ Lapse.slab S.τ) (μ : Fin 4) :
    fderivWithin ℝ f (Lapse.slab S.τ) z ((S.framed Ψ).e μ z) = S.d μ φ (S.coords Ψ z) :=
  Optical.Lapse.Labels.D_push hφ hf hz μ

end Entries

theorem framed_vacuum : (S.framed Ψ).Vacuum := Optical.Lapse.Labels.vacuum S.maximal.vacuum

theorem framed_maximal : (S.framed Ψ).Maximal := Optical.Lapse.Labels.maximal

theorem framed_coulomb (h : S.setting.Coulomb) : (S.framed Ψ).Coulomb :=
  Optical.Lapse.Labels.coulomb h

/-- The norms of the curvature, the connection and its derivatives on the full slab. -/
theorem framed_norms (p q : ℝ≥0∞) :
    (S.framed Ψ).mixed p q (S.framed Ψ).R = S.mixed (Ioo 0 S.τ) p q (S.len S.R) ∧
    (S.framed Ψ).mixed p q (S.framed Ψ).pairs = S.mixed (Ioo 0 S.τ) p q (S.len S.A) ∧
    (S.framed Ψ).mixed p q ((S.framed Ψ).full (S.framed Ψ).pairs) =
      S.mixed (Ioo 0 S.τ) p q (S.len (S.full S.A)) ∧
    (S.framed Ψ).mixed p q ((S.framed Ψ).d (S.framed Ψ).pairs) =
      S.mixed (Ioo 0 S.τ) p q (S.len (S.grad S.A)) ∧
    (S.framed Ψ).mixed p q (S.framed Ψ).pairs₀ = S.mixed (Ioo 0 S.τ) p q (S.len S.A₀) ∧
    (S.framed Ψ).mixed p q ((S.framed Ψ).d (S.framed Ψ).pairs₀) =
      S.mixed (Ioo 0 S.τ) p q (S.len (S.grad S.A₀)) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> refine S.framed_mixed Ψ (fun a z hz => ?_) p q
  · exact S.framed_R Ψ hz a
  · exact S.framed_conn Ψ hz _ _ _
  · exact S.framed_D Ψ (S.A_smooth a.2) (fun y hy => S.framed_conn Ψ hy _ _ _) hz a.1
  · exact S.framed_D Ψ (S.A_smooth a.2) (fun y hy => S.framed_conn Ψ hy _ _ _) hz a.1.succ
  · exact S.framed_conn Ψ hz _ _ _
  · exact S.framed_D Ψ (S.A₀_smooth a.2) (fun y hy => S.framed_conn Ψ hy _ _ _) hz a.1.succ

variable {S} {𝒯 : S.Convention} {C M ε : ℝ}

open Label

/-- (B3) and the first two terms of (B4) at the end time give the connection bounds of size
`Mε`. The faces of the convention do not enter. -/
theorem connection_bounds (h₀ : 0 ≤ M * ε)
    (h₃ : S.Φ 𝒯 b3 S.positive le_rfl ≤ ENNReal.ofReal (M * ε))
    (h₄ : S.Φ 𝒯 b4 S.positive le_rfl ≤ ENNReal.ofReal (M * ε)) :
    (S.framed Ψ).ConnectionBounds (M * ε) where
  nonneg := h₀
  spatial := by
    rw [(S.framed_norms Ψ ⊤ 2).2.1,(S.framed_norms Ψ ⊤ 2).2.2.1]
    exact (S.Φ_b3 𝒯 S.positive le_rfl).ge.trans h₃
  temporal := by
    rw [(S.framed_norms Ψ ⊤ 4).2.2.2.2.1,(S.framed_norms Ψ ⊤ 2).2.2.2.2.2]
    refine le_trans ?_ h₄
    rw [S.Φ_b4 𝒯 S.positive le_rfl]
    simp only [add_assoc]
    exact add_le_add le_rfl le_self_add

/-- The normal-coordinate data of a small Coulomb slab with (B1), (B3) and (B4) at the end time
are framed data of size `Mε`. -/
def normalData (hS : Small S C ε) (hM : 0 < M)
    (h₁ : S.Φ 𝒯 b1 S.positive le_rfl ≤ ENNReal.ofReal (M * ε))
    (h₃ : S.Φ 𝒯 b3 S.positive le_rfl ≤ ENNReal.ofReal (M * ε))
    (h₄ : S.Φ 𝒯 b4 S.positive le_rfl ≤ ENNReal.ofReal (M * ε)) :
    Lapse.NormalData S.τ (M * ε) where
  toFramed := S.framed Ψ
  time := hS.time
  size := mul_pos hM hS.size.1
  vacuum := S.framed_vacuum Ψ
  maximal := S.framed_maximal Ψ
  coulomb := S.framed_coulomb Ψ hS.coulomb
  curvature := by
    rw [(S.framed_norms Ψ ⊤ 2).1]
    exact (S.Φ_b1 𝒯 S.positive le_rfl).ge.trans h₁
  spatial := by
    refine le_trans (add_le_add le_rfl ?_)
      (connection_bounds Ψ (mul_pos hM hS.size.1).le h₃ h₄).spatial
    rw [(S.framed_norms Ψ ⊤ 2).2.2.2.1,(S.framed_norms Ψ ⊤ 2).2.2.1]
    refine eLpNorm_mono_enorm fun u => eLpNorm_mono_real fun x => ?_
    rw [Real.norm_of_nonneg (S.len_nonneg _ _)]
    exact S.grad_le _ _
  temporal := (connection_bounds Ψ (mul_pos hM hS.size.1).le h₃ h₄).temporal

/-- The original bootstrap assumptions give the connection bounds, for either face convention. -/
theorem Bootstrap.connection_bounds (h : S.Bootstrap 𝒯 M ε) (h₀ : 0 ≤ M * ε) :
    (S.framed Ψ).ConnectionBounds (M * ε) :=
  Slab.connection_bounds Ψ h₀ (h S.τ S.positive le_rfl b3 (by decide))
    (h S.τ S.positive le_rfl b4 (by decide))

/-- The corrected bootstrap assumptions give the connection bounds. -/
theorem Corrected.connection_bounds (h : S.Corrected 𝒯 M ε) (h₀ : 0 ≤ M * ε) :
    (S.framed Ψ).ConnectionBounds (M * ε) :=
  Slab.connection_bounds Ψ h₀ ((h S.τ S.positive le_rfl).2 b3 (by decide))
    ((h S.τ S.positive le_rfl).2 b4 (by decide))

/-- The framed data of size `Mε` of a small slab with the original bootstrap assumptions. -/
def Bootstrap.normalData (h : S.Bootstrap 𝒯 M ε) (hS : Small S C ε) (hM : 0 < M) :
    Lapse.NormalData S.τ (M * ε) :=
  Slab.normalData Ψ hS hM (h S.τ S.positive le_rfl b1 (by decide))
    (h S.τ S.positive le_rfl b3 (by decide)) (h S.τ S.positive le_rfl b4 (by decide))

/-- The framed data of size `Mε` of a small slab with the corrected bootstrap assumptions. -/
def Corrected.normalData (h : S.Corrected 𝒯 M ε) (hS : Small S C ε) (hM : 0 < M) :
    Lapse.NormalData S.τ (M * ε) :=
  Slab.normalData Ψ hS hM ((h S.τ S.positive le_rfl).2 b1 (by decide))
    ((h S.τ S.positive le_rfl).2 b3 (by decide)) ((h S.τ S.positive le_rfl).2 b4 (by decide))

end Curvature.Strategy.Slab
