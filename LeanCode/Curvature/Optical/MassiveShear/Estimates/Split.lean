import Curvature.Optical.MassiveShear.Differentiation.Statement

/-!
# The split of the shear on the cuts of a slab

For `st:fd115-2:shear-estimates`. In a chart of the whole cut `P_{t,v,ω}` the source
`F_τ = (0,2^{-1/2}d_Pτ)` belongs to area `L²`, the closure `𝔻₂` of the block on compact smooth
sections has a bijective shift by `i`, and `(X,V) = (𝔻₂+i)⁻¹F_τ`. The fields `X` and `Z = iV` are
real and continuous with all spatial and angular derivatives. A prepared family has such a split.
-/

open MeasureTheory Set
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Sphere Space)
open Heat.Parameter (Time)
open IsManifold (maximalAtlas)
open Massive (block₂ clifford₂)
open Parabolic (SpatialRegular)
open Sharp (X)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000

namespace Sheet

variable {S : ℝ} {G : Geometry S} {t : ℝ} {θ : Sphere} (C : Sheet G t θ)

/-- The chart is a bijection onto the whole cut `{u(t,·,ω) = v}`. -/
def Covers (v : ℝ) : Prop := BijOn C.κ univ {x | G.phase.u (t,x,θ) = v}

/-- In a chart of a cut the class of `(X,V)`, with `X = T₂` and `V = -iT₁`, is `(𝔻₂+i)⁻¹F_τ` in
the area `L²` space of the complex fibre `𝒱₂`. -/
structure Inverse (T₂ : ℝ × Space → (ℝ × Space) [×2]→L[ℝ] ℝ)
    (T₁ : ℝ × Space → (ℝ × Space) [×1]→L[ℝ] ℝ) : Prop where
  source : MemLp C.source 2 C.L.area
  shift : Function.Bijective (block₂.M C.L (clifford₂.closable C.L))
  value : MemLp (C.skew T₂ T₁) 2 C.L.area
  solution : value.toLp _ = block₂.B C.L (clifford₂.closable C.L) shift (source.toLp _)

end Sheet

/-- The split `(X,V) = (𝔻₂+i)⁻¹F_τ` on all cuts of a slab for the real fields `X = U` and
`Z = iV`. Here `X` is a symmetric trace-free screen tensor and `V` is a screen covector. Both
fields are continuous on the slab, including the caps, with all derivatives in `(x,ω)`. -/
structure Geometry.ShearSplit {S : ℝ} (G : Geometry S)
    (U : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ)
    (Z : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ) : Prop where
  screen₂ : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ∀ θ,
    AngularGeometry.pull (G.phase.proj p θ) (U p θ) = U p θ
  screen₁ : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ∀ θ,
    AngularGeometry.pull (G.phase.proj p θ) (Z p θ) = Z p θ
  traceFree : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ∀ θ, (G.phase.jet p θ).stf (U p θ) = U p θ
  regular (ψ : OpenPartialHomeomorph Sphere X) (hψ : ψ ∈ maximalAtlas 𝓘(ℝ,X) ∞ Sphere) :
    SpatialRegular ⊤ (Icc 0 S ×ˢ ((univ : Set Space) ×ˢ ψ.target))
        (fun z => U (z.1,z.2.1) (ψ.symm z.2.2)) ∧
      SpatialRegular ⊤ (Icc 0 S ×ˢ ((univ : Set Space) ×ˢ ψ.target))
        fun z => Z (z.1,z.2.1) (ψ.symm z.2.2)
  inverse : ∀ t ∈ Icc 0 S, ∀ (v : ℝ) (θ : Sphere), ∃ C : Sheet G t θ, C.Covers v ∧
    C.Inverse (fun p => U p θ) fun p => Z p θ

/-- The split depends only on the slab and the phase and not on the orientation. -/
theorem Geometry.ShearSplit.congr {S : ℝ} {G G' : Geometry S}
    (h : G.toOpticalSlab = G'.toOpticalSlab)
    {U : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ}
    {Z : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ} (H : G.ShearSplit U Z) :
    G'.ShearSplit U Z := by
  obtain ⟨s,h₁,o,h₂,h₃⟩ := G
  obtain ⟨s',h₁',o',h₂',h₃'⟩ := G'
  obtain rfl : s = s' := h
  refine ⟨H.screen₂,H.screen₁,H.traceFree,H.regular,fun t ht v θ => ?_⟩
  obtain ⟨C,hC,hI⟩ := H.inverse t ht v θ
  exact ⟨⟨C.time,C.κ,C.L,C.smooth,C.level,C.metric⟩,hC,⟨hI.source,hI.shift,hI.value,hI.solution⟩⟩

section Prepared

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    (D : Prepared K T prof S h η) (v : ℝ) (θ : Sphere) (t : Time S)

/-- The transported chart of a prepared face covers the cut. -/
theorem Prepared.sheet_covers : (D.sheet v θ t).Covers v := by
  have hb := (D.face v θ).bijective
  refine ⟨fun y _ => (hb.mapsTo (ClosedData.mem (p := (t.val,y)) t.property)).2,
    fun y _ y' _ he => ?_,fun x hx => ?_⟩
  · exact congrArg Prod.snd (hb.injOn (ClosedData.mem (p := (t.val,y)) t.property)
      (ClosedData.mem (p := (t.val,y')) t.property) (Prod.ext rfl he))
  · obtain ⟨⟨s,y⟩,_,hy⟩ := hb.surjOn (a := (t.val,x)) ⟨t.property,hx⟩
    obtain rfl : s = t.val := congrArg Prod.fst hy
    exact ⟨y,mem_univ y,congrArg Prod.snd hy⟩

variable {D} {U : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ}
    {Z : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ} (H : D.Split U Z)
include H

/-- The split of a prepared family in the transported chart of a cut. -/
theorem Prepared.Split.sheet_inverse :
    (D.sheet v θ t).Inverse (fun p => U p θ) fun p => Z p θ := by
  have hr := H.represents v θ t
  have h₁ : (fun y => D.source v θ (t.val,y)) = (D.sheet v θ t).source :=
    funext fun y => D.source_sheet v t θ y
  have h₂ : (fun y => D.components v θ U Z (t.val,y)) =
      (D.sheet v θ t).skew (fun p => U p θ) fun p => Z p θ := funext fun y => by
    have h := H.at_value t ((D.sheet v θ t).κ y) θ
    refine (H.components_eq v θ t y).trans ?_
    exact congrArg₂ (fun a b => (D.sheet v θ t).skewPair a b y) h.1 h.2
  have h₃ : MemLp (D.sheet v θ t).source 2 (D.cut v θ t).area := h₁ ▸ hr.source
  have h₄ := hr.ae
  rw [h₂] at h₄
  have h₅ : MemLp ((D.sheet v θ t).skew (fun p => U p θ) fun p => Z p θ) 2 (D.cut v θ t).area :=
    (Lp.memLp (D.solution v θ t)).ae_eq h₄
  have h₆ : D.sourceClass v θ t = h₃.toLp _ := by
    have h := D.sourceClass_ae v θ hr.source
    rw [h₁] at h
    exact Lp.ext (h.trans h₃.coeFn_toLp.symm)
  exact ⟨h₃,D.shift_bijective v θ t,h₅,(Lp.ext (h₅.coeFn_toLp.trans h₄.symm)).trans
    (congrArg (D.inverse v θ t) h₆)⟩

/-- A prepared family supplies the split on every cut. -/
theorem Prepared.Split.shearSplit : D.toGeometry.ShearSplit U Z where
  screen₂ := H.screen₂
  screen₁ := H.screen₁
  traceFree := H.traceFree
  regular _ hψ := H.spatialRegular hψ
  inverse t ht v θ := ⟨D.sheet v θ ⟨t,ht⟩,D.sheet_covers v θ ⟨t,ht⟩,H.sheet_inverse v θ ⟨t,ht⟩⟩

end Prepared

end Curvature.Optical.MassiveShear
