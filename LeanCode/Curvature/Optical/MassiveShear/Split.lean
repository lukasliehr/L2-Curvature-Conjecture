import Curvature.Optical.MassiveShear.BlockNorm
import Curvature.Optical.MassiveShear.Setting

/-!
# The split on a prepared face

Definition `st:fd116-2:split`. On every cut the closure of the block `D₂` on compact smooth sections
has a bijective shift by `i`, with the inverse `ℬ`. The class `U = (X,V) = ℬF_τ` solves the shifted
equation for `F_τ = (0,2^{-1/2}d_Pτ)`. Fields on the slab represent this class when their components
in the parallel frame do so on every cut. Continuous representatives agree pointwise.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry AngularGeometry.NormalSlab
open Angular (Sphere Space ChartPlane planeAt)
open Heat.Parameter (Time)
open Massive (Area W₂ Covector block₂ clifford₂ shift stf stfProject stfProject_mem
  stfProject_fixed stfProject_apply)
open Massive.Graph (graphCost)
open PhaseSlab (chiHat tau)
open Sharp (X)

attribute [local instance] InnerProductSpace.complexToReal

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000

namespace Face

variable {S : ℝ} {G : Geometry S} {v : ℝ} {θ : Sphere} (F : Face G v θ)

/-- The symmetric trace-free part of the complex components of a tensor of rank two. -/
def tensorPart (U : ℝ × Space → (ℝ × Space) [×2]→L[ℝ] ℝ) (z : ℝ × X) : stf ℂ :=
  ⟨_,stfProject_mem ℂ (WithLp.toLp 2 fun w => (F.comp U z w : ℂ))⟩

/-- The complex components of a tensor of rank one. -/
def covectorPart (V : ℝ × Space → (ℝ × Space) [×1]→L[ℝ] ℝ) (z : ℝ × X) : Covector :=
  WithLp.toLp 2 fun i => (F.comp V z ![i] : ℂ)

/-- The components in the parallel frame of a pair of real tensors of the ranks two and one, in the
complex fibre `𝒱₂` of the second block. -/
def pair (U : ℝ × Space → (ℝ × Space) [×2]→L[ℝ] ℝ)
    (V : ℝ × Space → (ℝ × Space) [×1]→L[ℝ] ℝ) (z : ℝ × X) : W₂ :=
  WithLp.toLp 2 (F.tensorPart U z,F.covectorPart V z)

variable {U : ℝ × Space → (ℝ × Space) [×2]→L[ℝ] ℝ} {V : ℝ × Space → (ℝ × Space) [×1]→L[ℝ] ℝ}
    {z : ℝ × X}

theorem covectorPart_apply (i : Fin 2) :
    F.covectorPart V z i = (V (F.Φ z) ![F.E z i] : ℂ) := by
  change ((V (F.Φ z) fun j => F.E z (![i] j) : ℝ) : ℂ) = _
  congr 2
  funext j
  fin_cases j
  rfl

/-- The components of a symmetric trace-free screen tensor are not changed by the projection. -/
theorem tensorPart_apply (hz : z ∈ ClosedData.cylinder 0 S X)
    (hs : AngularGeometry.pull (G.phase.proj (F.Φ z) θ) (U (F.Φ z)) = U (F.Φ z))
    (hU : (G.phase.jet (F.Φ z) θ).stf (U (F.Φ z)) = U (F.Φ z)) (i j : Fin 2) :
    (F.tensorPart U z).val ![i,j] = (U (F.Φ z) ![F.E z i,F.E z j] : ℂ) := by
  have he (i j : Fin 2) : (F.comp U z ![i,j]) = U (F.Φ z) ![F.E z i,F.E z j] := by
    rw [F.comp_apply]
    congr 1
    funext k
    fin_cases k <;> rfl
  have h := stf_pair (P := G.phase) (p := F.Φ z) hz.1 (mem_univ θ) (F.screenPair hz) hs i j
  rw [hU] at h
  change stfProject ℂ (WithLp.toLp 2 fun w => (F.comp U z w : ℂ)) ![i,j] = _
  rw [stfProject_apply,h]
  simp only [he]
  split_ifs <;> push_cast <;> rfl

end Face

private theorem solve {C₀ h η C B : ℝ} {P : Massive.Small C₀ h η}
    (H : ∃ M : Massive.Graph.Models block₂ P C, Massive.Slice.Transfer.Conclusion M clifford₂ B)
    (z : Area P.toPlane W₂) :
    ∃ u : block₂.gradGraph P.toPlane, (block₂.include₁ P.toPlane u,z) ∈
      (shift (block₂.core P.toPlane).closure Complex.I).graph ∧ ‖u‖ ≤ graphCost C * ‖z‖ := by
  obtain ⟨M,hM⟩ := H
  exact ⟨M.inverse M.plus z,(hM.graph.inverse M.plus z).1,(hM.graph.inverse M.plus z).2⟩

namespace Prepared

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    (D : Prepared K T prof S h η) (v : ℝ) (θ : Sphere)

/-- The cut `P_{t,v,ω}` in the transported chart with the parallel frame. -/
abbrev cut (t : Time S) : Massive.Plane := (D.plane v θ t).toPlane

/-- The shift of the closed block by `i` is a bijection from its domain onto area `L²`. -/
theorem shift_bijective (t : Time S) :
    Function.Bijective (block₂.M (D.cut v θ t) (clifford₂.closable (D.cut v θ t))) := by
  obtain ⟨M,hM⟩ := T.second (D.plane v θ t) D.small_c
  exact hM.graph.plus

/-- The inverse `ℬ = (𝔻₂ + i)⁻¹` on area `L²` of the complex second block. -/
def inverse (t : Time S) : Area (D.cut v θ t) W₂ →ₗ[ℂ] Area (D.cut v θ t) W₂ :=
  block₂.B (D.cut v θ t) (clifford₂.closable (D.cut v θ t)) (D.shift_bijective v θ t)

/-- `ℬz` is in the domain of the closed block and solves the shifted equation for `z`. -/
theorem inverse_graph (t : Time S) (z : Area (D.cut v θ t) W₂) : (D.inverse v θ t z,z) ∈
    (shift (block₂.core (D.cut v θ t)).closure Complex.I).graph :=
  block₂.M_B _ _ _ z

/-- The solution of the shifted equation in the domain is unique. -/
theorem inverse_unique {t : Time S} {u z : Area (D.cut v θ t) W₂}
    (h : (u,z) ∈ (shift (block₂.core (D.cut v θ t)).closure Complex.I).graph) :
    u = D.inverse v θ t z := by
  have hc := clifford₂.closable (D.cut v θ t)
  have h' : (u,z) ∈ (block₂.M (D.cut v θ t) hc).graph := h
  obtain ⟨w,hw,he⟩ := (LinearPMap.mem_graph_iff _).mp h'
  have h₁ := block₂.B_M (D.cut v θ t) hc (D.shift_bijective v θ t) w
  exact hw.symm.trans (h₁.symm.trans (congrArg (D.inverse v θ t) he))

/-- The inverse maps area `L²` boundedly into `H¹(P)`, uniformly over the cuts. -/
theorem inverse_bound (t : Time S) (z : Area (D.cut v θ t) W₂) :
    ∃ u : block₂.gradGraph (D.cut v θ t), block₂.include₁ (D.cut v θ t) u = D.inverse v θ t z ∧
      ‖u‖ ≤ graphCost T.C * ‖z‖ := by
  exact (solve (T.second (D.plane v θ t) D.small_c) z).imp fun u hu =>
    ⟨D.inverse_unique v θ hu.1,hu.2⟩

/-- The one-form `2^{-1/2}d_Pτ`. -/
def _root_.Curvature.Optical.MassiveShear.Geometry.sourceForm (G : Geometry S) (p : ℝ × Space)
    (θ : Sphere) : (ℝ × Space) →L[ℝ] ℝ :=
  (√2)⁻¹ • G.phase.gradP θ (fun q => tau G.phase q θ) p

/-- The components of the source `F_τ = (0,2^{-1/2}d_Pτ)`. -/
def source (z : ℝ × X) : W₂ :=
  (D.face v θ).pair 0 (fun p => AngularGeometry.one (D.sourceForm p θ)) z

open scoped Classical in
/-- The area class of the source, whenever it is square integrable. -/
def sourceClass (t : Time S) : Area (D.cut v θ t) W₂ :=
  if h : MemLp (fun y => D.source v θ (t.val,y)) 2 (D.cut v θ t).area then h.toLp _ else 0

theorem sourceClass_ae {t : Time S}
    (h : MemLp (fun y => D.source v θ (t.val,y)) 2 (D.cut v θ t).area) :
    ⇑(D.sourceClass v θ t) =ᵐ[(D.cut v θ t).area] fun y => D.source v θ (t.val,y) := by
  rw [sourceClass,dif_pos h]
  exact h.coeFn_toLp

/-- The solution `U = (X,V) = ℬF_τ` on a cut. -/
def solution (t : Time S) : Area (D.cut v θ t) W₂ := D.inverse v θ t (D.sourceClass v θ t)

/-- A continuous representative of the class `U` on a cut. -/
structure Represents (t : Time S) (u : X → W₂) : Prop where
  source : MemLp (fun y => D.source v θ (t.val,y)) 2 (D.cut v θ t).area
  continuous : Continuous u
  ae : ⇑(D.solution v θ t) =ᵐ[(D.cut v θ t).area] u

variable {D v θ} in
/-- Continuous representatives agree pointwise, since nonempty open sets have positive area. -/
theorem Represents.unique {t : Time S} {u u' : X → W₂} (hu : D.Represents v θ t u)
    (hu' : D.Represents v θ t u') : u = u' :=
  Measure.eq_of_ae_eq (hu.ae.symm.trans hu'.ae) hu.continuous hu'.continuous

/-- The components of the pair `(X,V)` for the real fields `X = U` and `Z = iV`. -/
def components (U : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ)
    (Z : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ) (z : ℝ × X) : W₂ :=
  (D.face v θ).pair (fun p => U p θ) 0 z - Complex.I • (D.face v θ).pair 0 (fun p => Z p θ) z

/-- Fields `U = X` and `Z = iV` on the slab which are screen tensors, with `X` symmetric and
trace-free, and represent the classes `U = (X,V)` on all cuts. -/
structure Split (U : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ)
    (Z : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ) : Prop where
  screen₂ : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ∀ θ,
    AngularGeometry.pull (D.phase.proj p θ) (U p θ) = U p θ
  screen₁ : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ∀ θ,
    AngularGeometry.pull (D.phase.proj p θ) (Z p θ) = Z p θ
  traceFree : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ∀ θ, (D.phase.jet p θ).stf (U p θ) = U p θ
  represents : ∀ v θ (t : Time S), D.Represents v θ t fun y => D.components v θ U Z (t.val,y)

end Prepared

namespace Geometry

variable {S : ℝ} (G : Geometry S)

/-- The residual `Y = χ̂ - X`. -/
def residual (U : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ) (p : ℝ × Space) (θ : Sphere) :
    (ℝ × Space) [×2]→L[ℝ] ℝ := two (chiHat G.phase p θ) - U p θ

/-- The derivative `F = D_ωY` of the residual in the direction `ϑ`, at a fixed spacetime point. -/
def residualD (U : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ) {θ : Sphere} (ϑ : planeAt θ)
    (p : ℝ × Space) : (ℝ × Space) [×2]→L[ℝ] ℝ :=
  G.phase.dang p (G.residual U p) θ (direction θ ϑ)

/-- The one-form `𝒬 = ½τκ - χ̂·κ`, with `(W·κ)_a = W_{ab}κ_b` in orthonormal components. -/
def quadratic (p : ℝ × Space) (θ : Sphere) : (ℝ × Space) →L[ℝ] ℝ :=
  (tau G.phase p θ / 2) • (G.phase.jet p θ).kappa -
    G.slab.mulV p (chiHat G.phase p θ) (G.phase.jet p θ).kappa

end Geometry
end Curvature.Optical.MassiveShear
