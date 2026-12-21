import Curvature.Bel.Extension
import Curvature.Bel.Region.Point
import Curvature.Measure.Coarea.Boundary

/-!
# Comparison chart and its closed inequalities

Definition 19.37 (`st:fd021-1:region`). The underlying sets do not
depend on the vacuum equation or any metric data. The relative chart
keeps its terminal slice, and the open case imposes no upper bound
on the chart itself.
-/

open Filter Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Bel

/-- Smooth local ambient representatives on the given side. -/
def ChartSmooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (O : Set ChartPoint) (f : ChartPoint → F) : Prop :=
  ∀ p ∈ O, Coarea.ExtendsAt ∞ O p f

namespace Region

structure Shape where
  W : Set ChartPoint
  relative : Bool
  final : ℝ
  speed : ℝ
  radius : ℝ
  height : ChartSpace → ℝ

namespace Shape

variable (S : Shape)

def allowed : Set ChartPoint := {p | S.relative = true → p.1 ≤ S.final}

def O : Set ChartPoint := S.W ∩ S.allowed

def projection : Set ChartSpace := Prod.snd '' S.O

def sideFunction (p : ChartPoint) := S.radius - ‖p.2‖ - S.speed * p.1

def omega : Set ChartPoint :=
  {p ∈ S.O | S.height p.2 ≤ p.1 ∧ p.1 ≤ S.final ∧ ‖p.2‖ + S.speed * p.1 ≤ S.radius}

def initial : Set ChartPoint := {p ∈ S.omega | p.1 = S.height p.2}

def side : Set ChartPoint := {p ∈ S.omega | S.sideFunction p = 0}

def leaf (t : ℝ) : Set ChartPoint := {p ∈ S.O | p.1 = t}

def spatialSlice (t : ℝ) : Set ChartSpace := {x | (t,x) ∈ S.O}

theorem allowed_eq : S.allowed = if S.relative then {p | p.1 ≤ S.final} else univ := by
  ext p
  cases h : S.relative <;> simp [allowed,h]

theorem allowed_closed : IsClosed S.allowed := by
  rw [allowed_eq]
  split
  · exact isClosed_le continuous_fst continuous_const
  · exact isClosed_univ

theorem unique (ho : IsOpen S.W) : UniqueDiffOn ℝ S.O := by
  rw [O,inter_comm,allowed_eq]
  apply UniqueDiffOn.inter _ ho
  split
  · have he : {p : ChartPoint | p.1 ≤ S.final} = Iic S.final ×ˢ (univ : Set ChartSpace) := by
      ext; simp
    rw [he]
    exact (uniqueDiffOn_Iic _).prod isOpen_univ.uniqueDiffOn
  · exact isOpen_univ.uniqueDiffOn

theorem spatialSlice_open (ho : IsOpen S.W) (t : ℝ) : IsOpen (S.spatialSlice t) := by
  let f := fun x : ChartSpace => (t,x)
  by_cases ht : S.relative = true → t ≤ S.final
  · have he : S.spatialSlice t = f ⁻¹' S.W := by
      ext x; exact ⟨fun h => h.1,fun h => ⟨h,ht⟩⟩
    rw [he]
    exact ho.preimage (continuous_const.prodMk continuous_id)
  · have he : S.spatialSlice t = ∅ := by ext; simp [spatialSlice,O,allowed,ht]
    rw [he]; exact isOpen_empty

theorem projection_open (ho : IsOpen S.W) : IsOpen S.projection := by
  have he : S.projection = ⋃ t, S.spatialSlice t := by
    ext x
    constructor
    · rintro ⟨⟨t,y⟩,hp,rfl⟩
      exact mem_iUnion.mpr ⟨t,hp⟩
    · intro hx
      obtain ⟨t,ht⟩ := mem_iUnion.mp hx
      exact ⟨(t,x),ht,rfl⟩
  rw [he]
  exact isOpen_iUnion (S.spatialSlice_open ho)

theorem side_nonneg {p : ChartPoint} (hp : p ∈ S.omega) : 0 ≤ S.sideFunction p := by
  unfold sideFunction
  linarith only [hp.2.2.2]

theorem omega_subset : S.omega ⊆ S.O := fun _ h => h.1

theorem initial_compact (hk : IsCompact S.omega)
    (hh : ContDiffOn ℝ ∞ S.height S.projection) : IsCompact S.initial := by
  have he : ContinuousOn (fun p : ChartPoint => S.height p.2) S.omega :=
    hh.continuousOn.comp continuous_snd.continuousOn fun p hp => ⟨p,hp.1,rfl⟩
  exact hk.of_isClosed_subset (hk.isClosed.isClosed_eq continuous_fst.continuousOn he)
    (fun _ hx => hx.1)

end Shape
end Region

namespace ChartSmooth

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {O : Set ChartPoint} {f : ChartPoint → F}

theorem smoothOn (h : ChartSmooth O f) : ContDiffOn ℝ ∞ f O := by
  intro p hp
  obtain ⟨g,U,ho,hu,hg,he⟩ := h p hp
  exact (hg.contDiffAt (ho.mem_nhds hu)).contDiffWithinAt.congr_of_eventuallyEq
    (by filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hu)]
        with y hy hy' using (he ⟨hy,hy'⟩).symm)
    (he ⟨hp,hu⟩).symm

theorem extension {S : Region.Shape} (h : ChartSmooth S.O f) (ho : IsOpen S.W)
    {K : Set ChartPoint} (hk : IsCompact K) (hs : K ⊆ S.O) :
    ∃ (U : Set ChartPoint) (g : ChartPoint → F), IsOpen U ∧ K ⊆ U ∧ U ⊆ S.W ∧
      ContDiff ℝ ∞ g ∧ EqOn g f (U ∩ S.O) := by
  obtain ⟨U,g,hu,hku,hw,hg,he⟩ := compact_extension ho hk hs (G := f) fun p hp => by
    obtain ⟨g,A,ha,hp',hg,he⟩ := h p (hs hp)
    exact ⟨S.W ∩ A,ho.inter ha,⟨(hs hp).1,hp'⟩,inter_subset_left,g,hg.mono inter_subset_right,
      fun x hx => he ⟨⟨hx.1.1,hx.2⟩,hx.1.2⟩⟩
  exact ⟨U,g,hu,hku,hw,hg,fun _ hx => he ⟨hx.1,hx.2.2⟩⟩

end ChartSmooth
end Curvature.Bel
