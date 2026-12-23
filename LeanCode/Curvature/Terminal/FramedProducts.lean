import Curvature.Connection.Fermi.Paths
import Curvature.Optical.NormalData.Comparison
import Curvature.Strategy.NormalGraph.CollarSetting
import Curvature.Strategy.Provisional.Phases
import Curvature.Strategy.Provisional.Slope
import Curvature.Strategy.Reference.Bootstrap

/-!
# Frames and phases on a compact normal product

Definition `st:fm198-2:framed`. The initial normal product of a smooth admissible development over
`[0,a]`, in global Cartesian labels, is a framed product for every smooth adapted frame. A framed
cover consists of finitely many closed intervals. On each of them the Coulomb frame is a Fermi frame
rotated by the exponential of a skew field. A phased product has a pair of signed phases, and a
chart comparison compares the metric with the Euclidean metric in the phase charts.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal

open Angular (Sphere)
open Bel (ChartPoint)
open Connection.Fermi (RotatedFrame)
open Coulomb (Mat₃)
open Harmonic (X)
open Optical
open Optical.Lapse (Framed slab)
open Optical.Lapse.Labels (framed)
open Optical.NormalData (Diffeomorphic Event Ψ)
open Restart.GraphSlab (interval)
open Strategy (Slab)
open Strategy.NormalGraph (SpaceData labelProduct developmentSlab label_product)
open Strategy.Provisional (PhasePair)
open Temporal (Leaf)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)

universe u

section Product

/-- A field that is smooth up to the time faces is smooth on every smaller time set. -/
theorem smooth_mono {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {J K : Set ℝ}
    {f : Event → V} (h : J ⊆ K) (hf : Optical.Slab.Smooth K f) :
    Optical.Slab.Smooth J f := fun z hz => by
  obtain ⟨U,k,ho,hU,hk,he⟩ := hf z ⟨h hz.1,hz.2⟩
  exact ⟨U,k,ho,hU,hk,he.filter_mono (nhdsWithin_mono _ (prod_mono h Subset.rfl))⟩

variable {S : ℝ} (B : Framed S) {a b : ℝ}

/-- The metric and the lapse of a framed product over a closed interval inside `[0,S]`. All
derivatives are taken within this interval, so they are one sided at both ends. -/
def window (hab : a < b) (hs : Icc a b ⊆ Icc 0 S) :
    SlabMetric (Time.Domain.closedInterval hab) where
  n := B.n
  h := B.g
  smooth_n := smooth_mono hs B.slabMetric.smooth_n
  smooth_h := smooth_mono hs B.slabMetric.smooth_h
  n_pos hp := B.n_pos ⟨hs hp.1,hp.2⟩
  h_symm hp := B.symmetric _ ⟨hs hp.1,hp.2⟩
  h_pos hp := B.positive ⟨hs hp.1,hp.2⟩

/-- The spatial fields `e₁, e₂, e₃` of the adapted frame. -/
def spatialFrame (j : Fin 3) (z : ChartPoint) : X := (B.e j.succ z).2

/-- One interval of a framed cover. The spatial fields F solve the Fermi equation
`D_T F_j = g(D_T T,F_j)T` with smooth orthonormal values on the left leaf, and
`e_j = ∑ F_i (exp φ)^i_j` for a jointly smooth skew field φ. The gradients `D_x F` and `D_x φ` are
smooth paths in every `H^q(dx)`, and φ is one in the space X of the elliptic theory. -/
structure FramedInterval (a b : ℝ) where
  lt : a < b
  subset : Icc a b ⊆ Icc 0 S
  F : Fin 3 → Event → X
  φ : Event → Mat₃
  rotated : RotatedFrame (window B lt subset) a b F φ (spatialFrame B)

/-- **Definition** `st:fm198-2:framed`: a framed cover. The adapted frame of the product satisfies
the Coulomb condition, and finitely many closed intervals of positive length in `[0,S]` have
interiors relative to `[0,S]` that cover `[0,S]`. -/
structure FramedCover where
  coulomb : B.Coulomb
  N : ℕ
  left : Fin N → ℝ
  right : Fin N → ℝ
  interval : ∀ j, FramedInterval B (left j) (right j)
  cover : ∀ t ∈ Icc 0 S, ∃ j, Icc (left j) (right j) ∈ 𝓝[Icc 0 S] t

variable {B}

/-- One interval over the full product is a framed cover. -/
def FramedInterval.cover (h : FramedInterval B 0 S) (hc : B.Coulomb) : FramedCover B where
  coulomb := hc
  N := 1
  left _ := 0
  right _ := S
  interval _ := h
  cover _ _ := ⟨0,self_mem_nhdsWithin⟩

/-- **Definition** `st:fm198-2:framed`: a chart comparison `C ≥ 1` of a phased product. For fixed
time, angle and sign the map `Ψ(x) = (u,d_ω u)(t,x,ω)` is a diffeomorphism onto `ℝ ⊕ T_ω^*S²`, and
the metric is comparable with the square of its differential. The angular differential holds x fixed
and the target has the Euclidean and the dual round product norm. -/
structure ChartComparison (Q : PhasePair B) (C : ℝ) : Prop where
  one_le : 1 ≤ C
  diffeomorphic : ∀ σ, Diffeomorphic (Icc 0 S) (Q.u σ)
  compared : ∀ σ, ∀ t ∈ Icc 0 S, ∀ (w : Sphere) (x v : X),
    C⁻¹ * ‖fderiv ℝ (Ψ (Q.u σ) t w) x v‖^2 ≤ B.g (t,x) v v ∧
      B.g (t,x) v v ≤ C * ‖fderiv ℝ (Ψ (Q.u σ) t w) x v‖^2

end Product

/-- The Coulomb condition on the spacetime is the one in the labels. -/
theorem coulomb_iff {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ} {F : ℝ × X → M}
    {s : ℝ} {h₀ : 0 < s} (P : NormalLapse.Product (V := X) I g (Time.Domain.closedInterval h₀) t F)
    (C : Connection.Setting I g t) (ho : ∀ p, ∃ z ∈ Lapse.slab s, F z = p) :
    (framed P C).Coulomb ↔ C.Coulomb := by
  refine ⟨fun h => C.coulomb_lower.mpr fun p j l => ?_,Lapse.Labels.coulomb⟩
  obtain ⟨z,hz,rfl⟩ := ho p
  refine Eq.trans ?_ (h z hz j l)
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun i _ => ?_)
    (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_)
  · exact (Lapse.Labels.D_push
      ((SmoothScalar.constant (Connection.sign j.succ)).mul (C.smooth_A i.succ j.succ l.succ))
      (fun y hy => Lapse.Labels.conn_push hy _ _ _) hz _).symm
  · rw [Lapse.Labels.conn_push hz,Lapse.Labels.conn_push hz]

section Development

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] [T2Space M] [SecondCountableTopology M]
    {a : ℝ} (ha : 0 < a) {g : BilinearField (𝓡∂ 4) M} {t : M → ℝ}
    [∀ s : interval ha, ChartedSpace X (Leaf (interval ha).toDomain t s)]
    [∀ s : interval ha, IsManifold 𝓘(ℝ,X) ∞ (Leaf (interval ha).toDomain t s)]
    {g₀ k₀ : BilinearField 𝓘(ℝ,X) X} {H : SpaceData g₀ k₀} {ι : X → M} {F : ℝ × X → M}
    (d : Development H.datum (𝓡∂ 4) (interval ha) g t ι F)

/-- **Definition** `st:fm198-2:framed`. The initial normal product of a smooth admissible
development over `[0,a]` in Cartesian labels, with a smooth adapted Coulomb frame on the spacetime
and a framed cover of its product. -/
structure FramedDevelopment where
  smooth : d.Smooth
  admissible : d.Admissible
  frame : ∀ p : M, Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) p)
  orthonormal : ∀ p, Observer.LorentzFrame (g p).toBilinForm (frame p) 0
  first : ∀ p, frame p 0 = normal (𝓡∂ 4) g t p
  smooth_frame : ∀ i, SmoothField (𝓡∂ 4) (fun p => frame p i)
  cover : FramedCover (labelProduct ha d smooth frame orthonormal first smooth_frame)

namespace FramedDevelopment

variable {ha} {d} (P : FramedDevelopment ha d)

/-- The spacetime with the adapted frame. -/
abbrev slab : Slab.{u} :=
  developmentSlab ha d P.smooth P.frame P.orthonormal P.first P.smooth_frame

/-- The framed product `[0,a] × ℝ³` in the labels. -/
abbrev product : Framed a :=
  labelProduct ha d P.smooth P.frame P.orthonormal P.first P.smooth_frame

/-- The adapted frame of the spacetime satisfies the Coulomb condition. -/
theorem coulomb : P.slab.setting.Coulomb := by
  refine (coulomb_iff (label_product ha d P.smooth) P.slab.setting fun p => ?_).mp P.cover.coulomb
  exact ⟨(t p,d.product.label p),⟨d.space.slab.values p,mem_univ _⟩,
    congrArg Subtype.val (d.product.map_label ⟨t p,d.space.slab.values p⟩ ⟨p,rfl⟩)⟩

/-- The included potential: the smooth representative of the slice-normalized scalar potential on
all leaves. -/
abbrev IsPotential (V : Fin 3 × Strategy.Pair → M → ℝ) : Prop := P.slab.SmoothPotential V

/-- There is at most one potential. -/
theorem potential_unique {V W : Fin 3 × Strategy.Pair → M → ℝ} (hV : P.IsPotential V)
    (hW : P.IsPotential W) : V = W := hV.unique hW

end FramedDevelopment

include d in
/-- The full fibre maps `X_s` are the corestrictions of the product, `X_0 = ι₀`, the inverse is
`pr₂ ∘ X⁻¹ ∘ j_s`, and `t(X(s,x)) = s`. For an admissibility witness `h = (t,φ)` with core K the
slice diffeomorphism `φ_s` satisfies `j_s ℓ_s φ_s⁻¹(y) = h⁻¹(s,y)`. -/
theorem fibre_maps (s : interval ha) :
    (∀ x, (d.slice s x).val = F (s,x)) ∧
    (∀ p, (d.slice s).symm p = d.product.label p.val) ∧
    (∀ x, (d.slice ⟨0,(interval ha).zero⟩ x).val = ι x) ∧
    (∀ x, t (F (s,x)) = s) ∧
    ∀ {U : Set (interval ha)} (A : d.space.EndAtlas U) (hs : s ∈ U) y,
      (A.inverse ⟨s,hs⟩ y).val = (A.homeo.symm (⟨s,hs⟩,y)).val :=
  ⟨fun _ => rfl,d.slice_inverse s,d.initial,d.product.level s s.property,
    fun A hs y => A.inverse_val ⟨s,hs⟩ y⟩

end Development

end Curvature.Terminal
