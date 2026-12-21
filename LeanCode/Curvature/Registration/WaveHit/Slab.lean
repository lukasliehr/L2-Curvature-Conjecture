import Curvature.Registration.WaveHit.Graphs
import Curvature.Registration.WaveHit.Patch

/-!
# The wave slices as a section of the clock and spatial coordinates

For `st:fd217-1:wave-hit`, first work in the increasing time of the
reversed physical slab. Spatial charts on its full leaves give both
inverse identities, including at the two faces.
-/

open Filter MeasureTheory Module Set IsManifold Manifold Metric
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Registration.WaveHit
open Harmonic (X)
open Scalar (Target)
open Einstein (point spacePart)
open SmallGraph (cylinder)
open Temporal (Leaf inclusion)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)
local notation "A" => 𝓘(ℝ,Target)
local notation "B" => 𝓘(ℝ,Temporal.Model)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold S ∞ N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] {a b : ℝ} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]

structure SlabChart (h : Physical I g J t F 0 b γ) (G : Target → Chart.Form Target)
    (a : ℝ) (χ : OpenPartialHomeomorph N X) where
  model : Model G a
  slab : h.Smooth
  lapse : ∀ p, Curvature.lapse I g t p ≤ 1
  W : Set M
  Y : M → Target
  isOpen : IsOpen W
  smooth : ContMDiff I A ∞ Y
  ext : HasChartExtensions I A Y
  inj : InjOn Y W
  into : MapsTo Y W (cylinder a 6)
  inv : ∀ p ∈ W, (mvfderiv I Y p).IsInvertible
  metric : ∀ p ∈ W, ∀ v w, g p v w = G (Y p) (mvfderiv I Y p v) (mvfderiv I Y p w)
  slices : ∀ s : J, ∃ (e : OpenPartialHomeomorph (Leaf J t s) X) (k : X → ℝ),
    e ∈ maximalAtlas S ∞ (Leaf J t s) ∧ e.source = inclusion J t s ⁻¹' W ∧
    e.target = ball 0 3 ∧ (∀ p : Leaf J t s, e p = spatial Y p.val) ∧
    ContDiffOn ℝ ∞ k (ball 0 3) ∧ ∀ x ∈ ball (0:X) 3,
      Y (e.symm x).val = point (k x) x ∧ |k x| ≤ 1/100 ∧ ‖fderiv ℝ k x‖ ≤ 1/100 ∧
      ‖pushedNormal I g t Y (e.symm x).val - axis 0‖ ≤ 1/100
  face : ∀ x, F (b,x) ∈ W ↔ x ∈ χ.source ∧ χ x ∈ ball (0:X) 3
  terminal : ∀ x, F (b,x) ∈ W → Y (F (b,x)) = point 0 (χ x)
  center : ∀ x ∈ χ.source, χ x = 0 → ∀ v ∈ Icc 0 b,
    F (v,x) ∈ W ∧ ‖spatial Y (F (v,x))‖ < 2

namespace SlabChart

variable {h : Physical I g J t F 0 b γ} {G : Target → Chart.Form Target}
    {χ : OpenPartialHomeomorph N X}

theorem of_graphs (hG : Model G a) (hs : h.Smooth) (hl : ∀ p, Curvature.lapse I g t p ≤ 1)
    {c : J} {e : OpenPartialHomeomorph (Leaf J t c) X} (hc : c.val = b)
    (hg : SmallGraph.Conclusion h (cylinder a 6) G e (1/100))
    (he : χ.source = (h.slice c) ⁻¹' e.source) (hχ : ∀ x ∈ χ.source, e (h.slice c x) = χ x) :
    Nonempty (SlabChart h G a χ) := by
  obtain ⟨Y,W,hw,hy,hx,hi,hm,ht,hu,hd,h₀,h₁⟩ := hg
  have H (x) : (h.slice c x).val = F (b,x) := by rw [h.slice_apply,hc]
  have hw' (x) : F (b,x) ∈ W ↔ x ∈ χ.source ∧ χ x ∈ ball (0:X) 3 := by
    rw [← H x]
    change h.slice c x ∈ inclusion J t c ⁻¹' W ↔ _
    rw [hd]
    constructor
    · rintro ⟨h₁,h₂⟩
      have hh : x ∈ χ.source := he.ge h₁
      exact ⟨hh,(hχ _ hh) ▸ (show e (h.slice c x) ∈ ball (0:X) 3 from h₂)⟩
    · rintro ⟨hx,hx'⟩
      exact ⟨he.le hx,show e (h.slice c x) ∈ ball (0:X) 3 by rw [hχ _ hx]; exact hx'⟩
  refine ⟨hG,hs,hl,W,Y,hw,hy,hx,hi,hm,fun p hp => (ht p hp).1,fun p hp => (ht p hp).2,
    hu,hw',?_,?_⟩
  · intro x hx
    have hh := (hw' x).mp hx
    rw [← H x] at hx ⊢
    rw [h₀ _ hx,hχ _ hh.1]
  · intro x hx hz v hv
    have hv' := h₁ (h.slice c x) (he.le hx) (by rw [hχ _ hx,hz]; simp) v hv
    have hy' : h.param.label (h.slice c x).val = x := h.param.label_map c x
    rwa [hy'] at hv'

variable (U : SlabChart h G a χ)

theorem coords_inj : InjOn (coordinates t U.Y) U.W := by
  intro p hp q hq he
  let s : J := ⟨t p,h.space.slab.values p⟩
  let u : Leaf J t s := ⟨p,rfl⟩
  let v : Leaf J t s := ⟨q,(congrArg Prod.fst he).symm⟩
  obtain ⟨e,_,_,he',_,hz,_⟩ := U.slices s
  exact congrArg Subtype.val (e.injOn (show u ∈ e.source from he'.ge hp)
    (show v ∈ e.source from he'.ge hq) (by rw [hz,hz]; exact congrArg Prod.snd he))

theorem coords_mem {p : M} (hp : p ∈ U.W) : coordinates t U.Y p ∈ strip b := by
  let s : J := ⟨t p,h.space.slab.values p⟩
  let u : Leaf J t s := ⟨p,rfl⟩
  obtain ⟨e,_,_,he,ht,hz,_⟩ := U.slices s
  refine ⟨h.interval.le s.property,?_⟩
  have hh := ht.le (e.map_source (show u ∈ e.source from he.ge hp))
  rw [hz] at hh
  exact hh

theorem normal_bound {p : M} (hp : p ∈ U.W) :
    ‖pushedNormal I g t U.Y p - axis 0‖ ≤ 1/100 := by
  let s : J := ⟨t p,h.space.slab.values p⟩
  let u : Leaf J t s := ⟨p,rfl⟩
  obtain ⟨e,_,_,he,ht,_,_,hk⟩ := U.slices s
  have hu : u ∈ e.source := he.ge hp
  have hh := (hk (e u) (ht.le (e.map_source hu))).2.2.2
  rw [e.left_inv hu] at hh
  exact hh

theorem coords_surj {z : Temporal.Model} (hz : z ∈ strip b) :
    ∃ p ∈ U.W, coordinates t U.Y p = z := by
  let s : J := ⟨z.1,h.interval.ge hz.1⟩
  obtain ⟨e,_,_,he,ht,hx,_⟩ := U.slices s
  have hm := ht.ge hz.2
  exact ⟨(e.symm z.2).val,he.le (e.map_target hm),Prod.ext (e.symm z.2).property
    ((hx _).symm.trans (e.right_inv hm))⟩

def D : Temporal.Model → M :=
  letI : Nonempty M := ⟨F (0,Classical.arbitrary N)⟩
  Function.invFunOn (coordinates t U.Y) U.W

def height (z : Temporal.Model) : ℝ := U.Y (U.D z) 0

theorem D_spec {z : Temporal.Model} (hz : z ∈ strip b) :
    U.D z ∈ U.W ∧ coordinates t U.Y (U.D z) = z := by
  letI : Nonempty M := ⟨F (0,Classical.arbitrary N)⟩
  exact Function.invFunOn_pos (U.coords_surj hz)

theorem D_inv {p : M} (hp : p ∈ U.W) :
    U.D (coordinates t U.Y p) = p := by
  letI : Nonempty M := ⟨F (0,Classical.arbitrary N)⟩
  exact U.coords_inj.leftInvOn_invFunOn hp

theorem D_value {z : Temporal.Model} (hz : z ∈ strip b) :
    U.Y (U.D z) = point (U.height z) z.2 := by
  have he : spacePart (U.Y (U.D z)) = z.2 := congrArg Prod.snd (U.D_spec hz).2
  rw [← he]
  exact (Einstein.point_spacePart _).symm

end SlabChart
end Curvature.Registration.WaveHit
