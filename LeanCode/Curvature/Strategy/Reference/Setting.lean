import Curvature.Initial.Cap.Data
import Curvature.Introduction.Development.AtlasCut
import Curvature.Strategy.Framed.Slab
import Curvature.Strategy.Restrict.Small
import Curvature.Strategy.SignedFamily.Fixed

/-!
# Reference slabs

Definition `st:low-reference:setting`. A reference slab is an `ε`-small Coulomb slab with lapse at
most one, global labels of the initial leaf, and a pair of signed phases with antipodal initial
values. In the labels the initial pair is a reference datum, or the physical normalization
`(g_J(4x),4k_J(4x))` of a cutoff input. The sign of the second form is part of the input: the
reversed input gives `(g_J(4x),-4k_J(4x))`. The phases give the fixed phase family, its null family
and the norms `𝔉_s`, `𝔈_s`. All data restrict to prefixes.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Strategy

open Angular (Sphere)
open Extension.Classical (Choices Setup ReferenceData matrixField Matrix3)
open Harmonic (X)
open Initial.Annulus (Parameters CutoffInput)
open Optical (Lapse.Framed)
open RicciCoordinates (form)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)

universe u v

/-- The nonempty faces of a signed phase family, with their births. -/
def SignedFamily.nullFamily {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold A₄ ∞ M] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] [T2Space M] {Γ : Type v} [MeasurableSpace Γ]
    {g : BilinearField A₄ M} {t : M → ℝ} {T : ℝ} {hT : 0 < T}
    [∀ s : Time.Domain.closedInterval hT,
      ChartedSpace X (Temporal.Leaf (Time.Domain.closedInterval hT) t s)]
    [∀ s : Time.Domain.closedInterval hT,
      IsManifold S₃ ∞ (Temporal.Leaf (Time.Domain.closedInterval hT) t s)]
    {D : PhaseSlab g t hT} {ν : Measure Γ} (F : SignedFamily D ν) :
    Set (Atoms.Face.{u} g (Time.Domain.closedInterval hT) t T) :=
  {H | Nonempty H.carrier ∧ ∃ γ θ, ∃ h : F.birth γ < T, ∃ v, H = F.face θ h v}

namespace Slab

variable (S : Slab.{u}) (Ψ : Harmonic.X ≃ₘ^∞⟮S₃,S₃⟯ S.Leaf S.zero)

/-- The second form of the leaves in the labels. -/
theorem framed_second (u : S.J) (x v w : Harmonic.X) :
    inducedField S₃ S₃ (S.labels Ψ u) (S.k u) x v w = (S.framed Ψ).product.k (u,x) v w := by
  have hj : MDifferentiableAt S₃ A₄ (S.j u) (S.labels Ψ u x) :=
    (S.maximal.slab.smooth u).mdifferentiableAt (by simp)
  have hl : MDifferentiableAt S₃ S₃ (S.labels Ψ u) x :=
    (S.labels Ψ u).contMDiff.mdifferentiableAt (by simp)
  have h (y : Harmonic.X) :
      mfderiv S₃ A₄ (S.j u) (S.labels Ψ u x) (mfderiv S₃ S₃ (S.labels Ψ u) x y) =
      Optical.Lapse.Labels.push A₄ S.g S.t (S.coords Ψ) (u,x) (0,y) := by
    refine Eq.trans ?_ ((zero_add _).symm.trans (congrArg (· + _) (zero_smul ℝ _).symm))
    exact (mfderiv_comp_apply x hj hl y).symm
  rw [Optical.Lapse.Framed.product_k,inducedField_apply]
  refine ((S.maximal.space.ambient_second S.maximal.clock u (S.labels Ψ u x) _ _).2).trans ?_
  refine Eq.trans ?_ (Optical.Lapse.Labels.k_push (S.coords_product Ψ) (z := ((u:ℝ),x))
    ⟨u.property,mem_univ _⟩ v w).symm
  rw [h,h]
  rfl

/-- The labels at time zero are the given ones. -/
theorem labels_zero (x : Harmonic.X) : S.labels Ψ S.zero x = Ψ x := S.flow_zero _

/-- The labels of a prefix. -/
def restrictLabels {s : ℝ} (h₀ : 0 < s) (hs : s ≤ S.τ) :
    Harmonic.X ≃ₘ^∞⟮S₃,S₃⟯ (S.restrict h₀ hs).Leaf (S.restrict h₀ hs).zero :=
  Ψ.trans (S.label h₀ hs).symm

/-- A field on the initial leaf has the same components in the labels of a prefix. -/
theorem restrict_component {s : ℝ} (h₀ : 0 < s) (hs : s ≤ S.τ)
    {B : BilinearField S₃ (S.Leaf S.zero)}
    {B' : BilinearField S₃ ((S.restrict h₀ hs).Leaf (S.restrict h₀ hs).zero)}
    (h : inducedField S₃ S₃ (S.label h₀ hs) B = B') :
    inducedField S₃ S₃ (S.restrictLabels Ψ h₀ hs) B' = inducedField S₃ S₃ Ψ B := by
  rw [← h,IsometricPullback.induced_comp (S.restrictLabels Ψ h₀ hs).contMDiff
    (S.label h₀ hs).contMDiff]
  exact congrArg (fun f => inducedField S₃ S₃ f B)
    (funext fun x => (S.label h₀ hs).apply_symm_apply (Ψ x))

/-- The normal product of a prefix in its labels. -/
theorem restrict_coords {s : ℝ} (h₀ : 0 < s) (hs : s ≤ S.τ) {r : ℝ} (hr : r ∈ Icc 0 s)
    (x : Harmonic.X) :
    S.inc h₀ hs ((S.restrict h₀ hs).coords (S.restrictLabels Ψ h₀ hs) (r,x)) =
      S.coords Ψ (r,x) :=
  (S.inc_X h₀ hs hr _).trans (congrArg (fun z => S.X (r,z))
    ((S.label h₀ hs).apply_symm_apply (Ψ x)))

end Slab

/-- The two alternatives for the initial pair of a reference slab: a reference datum, that is, the
fields of the extension theorem at a size below its threshold, or the physical normalization of a
cutoff input with one full set of annulus witnesses. -/
inductive InitialPair {c : Choices} (U : Setup c) : Type _
  | reference (Z : ReferenceData U) : InitialPair U
  | physical (p : Parameters U) (D : CutoffInput p) : InitialPair U

namespace InitialPair

variable {c : Choices} {U : Setup c}

/-- The Cartesian entries of the metric. -/
def g : InitialPair U → X → Matrix3
  | reference Z => matrixField Z.g
  | physical _ D => D.h

/-- The Cartesian entries of the second form. -/
def k : InitialPair U → X → Matrix3
  | reference Z => matrixField Z.k
  | physical _ D => D.l

/-- The physical normalization is the dilation of the joined pair. -/
theorem physical_entries (p : Parameters U) (D : CutoffInput p) (x : X) :
    (physical p D).g x = matrixField D.w.g ((4:ℝ) • x) ∧
      (physical p D).k x = (4:ℝ) • matrixField D.w.k ((4:ℝ) • x) := ⟨rfl,rfl⟩

/-- Reversing the input second form reverses the second form of the pair. -/
theorem physical_reversed (p : Parameters U) (D : CutoffInput p) :
    (physical p D.reversed).g = (physical p D).g ∧
      (physical p D.reversed).k = -(physical p D).k := ⟨D.sign.1,D.sign.2.2.1⟩

end InitialPair

/-- **Definition** `st:low-reference:setting`, item (1). A reference slab of size `ε` for the
extension choices `U`, with the initial constant `C_I` of the small Coulomb slab. The normal
product in the labels is `S.coords label`. -/
structure ReferenceSlab {c : Choices} (U : Setup c) (C_I ε : ℝ) where
  S : Slab.{u}
  small : Small S C_I ε
  lapse_le : ∀ p, S.n p ≤ 1
  label : X ≃ₘ^∞⟮S₃,S₃⟯ S.Leaf S.zero
  pair : InitialPair U
  metric : ∀ x, inducedField S₃ S₃ label (S.h S.zero) x = form (pair.g x)
  second : ∀ x, inducedField S₃ S₃ label (S.k S.zero) x = form (pair.k x)
  seed : S.Leaf S.zero × Sphere → ℝ
  smooth_seed : ContMDiff (𝓘(ℝ,X).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞ seed
  phases : Phases S
  plus : ∀ y θ, phases.u ⟨1,Or.inr rfl⟩ (y.val,θ) = seed (y,θ)
  minus : ∀ y θ, phases.u ⟨-1,Or.inl rfl⟩ (y.val,θ) = -seed (y,-θ)

namespace ReferenceSlab

variable {c : Choices} {U : Setup c} {C_I ε : ℝ} (R : ReferenceSlab.{u} U C_I ε)

theorem time : R.S.τ ≤ 1 := R.small.time

theorem lapse (p : R.S.M) : 0 < R.S.n p ∧ R.S.n p ≤ 1 := ⟨R.S.n_pos p,R.lapse_le p⟩

/-- The framed normal product in the labels. -/
def framed : Lapse.Framed R.S.τ := R.S.framed R.label

private theorem labels_eq : (R.S.labels R.label R.S.zero : X → R.S.Leaf R.S.zero) = R.label :=
  funext (R.S.labels_zero R.label)

/-- The initial pair of the framed product. -/
theorem framed_pair (x : X) : R.framed.g (0,x) = form (R.pair.g x) ∧
    ∀ v w, R.framed.product.k (0,x) v w = form (R.pair.k x) v w := by
  constructor
  · have h := congrFun (R.S.framed_metric R.label R.S.zero) x
    rw [R.labels_eq,R.metric] at h
    exact h.symm
  · intro v w
    have h := R.S.framed_second R.label R.S.zero x v w
    rw [R.labels_eq,R.second] at h
    exact h.symm

/-- The fixed phase family. -/
def family : SignedFamily (R.S.phaseSlab R.time) (fixedMeasure R.S) := R.phases.family R.time

/-- The null family of the fixed phases. -/
def nullFamily : Set (Atoms.Face.{u} R.S.g R.S.J R.S.t R.S.τ) := R.family.nullFamily

/-- The signed phase bounds with the constant `C_b`. -/
def Bounds (C_b : ℝ) : Prop := R.family.Bounds C_b

/-- At a lapse at least one half the slab has the ambient setting of the bilinear estimates. -/
theorem atoms (h : ∀ p, 1/2 ≤ R.S.n p) :
    Nonempty (Atoms.FramedSlab R.S.g R.S.J R.S.t 0 R.S.τ R.S.o) :=
  ⟨⟨R.S.maximal,by rw [sub_zero]; exact R.time,R.S.frame,R.S.orthonormal,R.S.first,R.S.smooth,
    fun p => ⟨h p,(R.lapse_le p).trans (by norm_num)⟩⟩⟩

/-- `𝔉_s(φ)` for a function on the prefix `[0,s]`. -/
def flux {s : ℝ} (h₀ : 0 < s) (hs : s ≤ R.S.τ) (φ : (R.S.restrict h₀ hs).M → ℝ) : ℝ≥0∞ :=
  R.phases.sliceFlux R.time h₀ hs φ

/-- `𝔈_s(φ)` for a function on the prefix `[0,s]`. -/
def energy {s : ℝ} (h₀ : 0 < s) (hs : s ≤ R.S.τ) (φ : (R.S.restrict h₀ hs).M → ℝ) : ℝ≥0∞ :=
  R.phases.sliceEnergy h₀ hs φ

/-- The restriction to a prefix is a reference slab with the same parameters. -/
def restrict {s : ℝ} (h₀ : 0 < s) (hs : s ≤ R.S.τ) : ReferenceSlab.{u} U C_I ε where
  S := R.S.restrict h₀ hs
  small := R.small.restrict h₀ hs
  lapse_le p := (R.S.restrict_n h₀ hs p).trans_le (R.lapse_le _)
  label := R.S.restrictLabels R.label h₀ hs
  pair := R.pair
  metric x := (congrFun (R.S.restrict_component R.label h₀ hs
    (R.S.leaf_metric h₀ hs (R.S.restrict h₀ hs).zero)) x).trans (R.metric x)
  second x := (congrFun (R.S.restrict_component R.label h₀ hs
    (R.S.leaf_second h₀ hs (R.S.restrict h₀ hs).zero)) x).trans (R.second x)
  seed w := R.seed (R.S.label h₀ hs w.1,w.2)
  smooth_seed := R.smooth_seed.comp
    (((R.S.label h₀ hs).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  phases := R.phases.restrict h₀ hs
  plus y θ := R.plus (R.S.label h₀ hs y) θ
  minus y θ := R.minus (R.S.label h₀ hs y) θ

/-- The norms `𝔉_s` of the full slab are those of the fixed family of the prefix. -/
theorem flux_restrict {s : ℝ} (h₀ : 0 < s) (hs : s ≤ R.S.τ) (φ : (R.S.restrict h₀ hs).M → ℝ) :
    R.flux h₀ hs φ = ⨆ (γ : FixedIndex (R.S.restrict h₀ hs)) (θ : Sphere) (v : ℝ),
      eLpNorm ((R.restrict h₀ hs).family.angularLength γ θ φ) 2
        ((R.restrict h₀ hs).family.faceMeasure γ θ v) :=
  R.phases.sliceFlux_prefix R.time h₀ hs φ

end ReferenceSlab
end Curvature.Strategy
