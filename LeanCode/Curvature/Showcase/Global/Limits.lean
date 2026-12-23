import Curvature.Showcase.Global.Pieces
import Curvature.Showcase.Interface
import Curvature.Terminal.Collar.Cauchy

/-!
# Causal curves of labels have limits in a globally hyperbolic slab

If every level of the clock is a Cauchy hypersurface, a causal curve `x` of labels on `(a,b)` has
limits at both ends. The graph `s ↦ F(s,x(s))` is a future causal curve. Suppose that `x` has no
limit at `b` and restrict the graph to `[α,b)`. Within the clock interval `[α,b]` it is
inextendible, so it meets the level `b`. This is impossible, since its clock is the parameter.
The argument at `a` is the same with `(a,α]`.
-/

open Set Filter MeasureTheory Manifold
open scoped ContDiff Topology
noncomputable section

set_option synthInstance.maxSize 1024

universe u v w z

namespace Curvature.Showcase

local notation "𝓘₃" => 𝓘(ℝ, E3)

variable {S : Type u} [TopologicalSpace S] [ChartedSpace E3 S] [IsManifold 𝓘₃ ∞ S]
    {E : Type v} {H : Type w} {M : Type z} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ} {F : ℝ × S → M}
    [∀ s : J, ChartedSpace E3 (Temporal.Leaf J t s)]
    [∀ s : J, IsManifold 𝓘₃ ∞ (Temporal.Leaf J t s)]
    {h : Temporal.Space I g J t} {P : Temporal.Parametrization I g J t F} {T : ℝ}
    {n : ℝ → S → ℝ} {γ : ℝ → Metric S} {κ : ℝ → Tensor2 S} {a b : ℝ} {x : ℝ → S}

theorem CausalOn.continuousAt (hx : CausalOn n γ x (Ioo a b)) {s : ℝ} (hs : s ∈ Ioo a b) :
    ContinuousAt x s := by
  obtain ⟨⟨ε,hε,hl,hr⟩,_⟩ := hx s hs
  have h₁ := (hl s ⟨by linarith,le_rfl⟩).continuousWithinAt
  have h₂ := (hr s ⟨le_rfl,by linarith⟩).continuousWithinAt
  refine (h₁.union h₂).continuousAt ?_
  rw [Icc_union_Icc_eq_Icc (by linarith) (by linarith)]
  exact Icc_mem_nhds (by linarith) (by linarith)

namespace Represents

omit [∀ s : J, IsManifold 𝓘₃ ∞ (Temporal.Leaf J t s)] in
theorem interior_carrier (R : Represents h P T n γ κ) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
    Ioo a b ⊆ interior J.carrier := by
  rw [R.carrier,interior_Icc]
  exact Ioo_subset_Ioo ha.1 hb.2

/-- A `C¹` piece of a causal curve of labels has a causal graph. -/
theorem graph_piece (R : Represents h P T n γ κ) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    (hx : CausalOn n γ x (Ioo a b)) {c d : ℝ} (hcd : c < d) (hK : Icc c d ⊆ Ioo a b)
    (hs : ContMDiffOn 𝓘(ℝ) 𝓘₃ 1 x (Icc c d)) :
    Causal.Piece I g (normal I g t) (fun s => F (s,x s)) c d := by
  refine Global.graph_piece_of_interior P h hcd (hK.trans (R.interior_carrier ha hb)) hs
    fun s hs' => ?_
  have hm := Ioo_subset_Icc_self hs'
  have hT : s ∈ Icc 0 T := R.carrier ▸ interior_subset (R.interior_carrier ha hb (hK hm))
  rw [R.lapse s hT,R.metric s hT]
  exact (hx s (hK hm)).2 ((hs.mdifferentiableOn one_ne_zero s hm).mdifferentiableAt
    (Icc_mem_nhds hs'.1 hs'.2))

/-- The graph of a causal curve of labels is a future causal curve of the spacetime. -/
theorem graph_curve (R : Represents h P T n γ κ) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    (hx : CausalOn n γ x (Ioo a b)) {D : Time.Domain} (hD : D.carrier ⊆ Ioo a b) :
    Causal.Curve I g (normal I g t) D (fun s => F (s,x s)) := by
  constructor
  · intro s hs
    exact (Global.param_contMDiffAt P (R.interior_carrier ha hb (hD hs)) (x s)).continuousAt
      |>.comp_continuousWithinAt (f := fun r => (r,x r))
        (continuousAt_id.prodMk (hx.continuousAt (hD hs))).continuousWithinAt
  intro c hc d hd hcd
  have hsub : Icc c d ⊆ Ioo a b := (D.connected.out hc hd).trans hD
  refine Global.pieces_of_local hcd (fun s hs => ?_) fun s hs => ?_
  · have hs' := hsub (Ioc_subset_Icc_self hs)
    obtain ⟨⟨ε,hε,hl,_⟩,_⟩ := hx s hs'
    obtain ⟨r,hr,hrs⟩ := exists_between (max_lt hs'.1 (sub_lt_self s hε))
    exact ⟨r,hrs,R.graph_piece ha hb hx hrs
      (fun u hu => ⟨(le_max_left _ _).trans_lt (hr.trans_le hu.1),hu.2.trans_lt hs'.2⟩)
      (hl.mono (Icc_subset_Icc ((le_max_right _ _).trans hr.le) le_rfl))⟩
  · have hs' := hsub (Ico_subset_Icc_self hs)
    obtain ⟨⟨ε,hε,_,hr⟩,_⟩ := hx s hs'
    obtain ⟨r,hsr,hrb⟩ := exists_between (lt_min hs'.2 (lt_add_of_pos_right s hε))
    exact ⟨r,hsr,R.graph_piece ha hb hx hsr
      (fun u hu => ⟨hs'.1.trans_le hu.1,hu.2.trans_lt (hrb.trans_le (min_le_left _ _))⟩)
      (hr.mono (Icc_subset_Icc le_rfl (hrb.le.trans (min_le_right _ _))))⟩

omit [IsManifold 𝓘₃ ∞ S] [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    [∀ s : J, IsManifold 𝓘₃ ∞ (Temporal.Leaf J t s)]
    [∀ s : J, ChartedSpace E3 (Temporal.Leaf J t s)] in
/-- A limit of the graph gives the limit of the labels. -/
theorem label_tendsto (P : Temporal.Parametrization I g J t F) {D : Time.Domain}
    (hD : D.carrier ⊆ J.carrier) {f : Filter D} {p : M}
    (hp : Tendsto (fun u : D => F (u.val,x u.val)) f (𝓝 p)) :
    Tendsto (fun u : D => x u.val) f (𝓝 (P.label p)) := by
  have hl : Continuous P.label := P.homeo.symm.continuous.snd
  exact ((hl.tendsto p).comp hp).congr fun u => P.label_map ⟨u.val,hD u.property⟩ (x u.val)

/-- **The Cauchy property gives limits of causal curves of labels at both ends.** -/
theorem limits_of_cauchy (R : Represents h P T n γ κ)
    (hc : ∀ s ∈ J.carrier, Causal.Cauchy I g (normal I g t) (I.boundary M) t s) :
    ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a < b → ∀ x, CausalOn n γ x (Ioo a b) →
      (∃ p, Tendsto x (𝓝[>] a) (𝓝 p)) ∧ ∃ p, Tendsto x (𝓝[<] b) (𝓝 p) := by
  intro a ha b hb hab x hx
  have amb := Terminal.Collar.ambient h P hc
  obtain ⟨α,haα,hαb⟩ := exists_between hab
  have hJ : Icc a b ⊆ J.carrier := R.carrier ▸ Icc_subset_Icc ha.1 hb.2
  constructor
  · by_contra hn
    let D : Time.Domain := ⟨⟨Ioc a α,ordConnected_Ioc⟩,by
      obtain ⟨β,h₁,h₂⟩ := exists_between haα
      exact ⟨β,⟨h₁,h₂.le⟩,α,⟨haα,le_rfl⟩,h₂⟩⟩
    let A : Time.Domain := Time.Domain.closedInterval haα
    have hA : A.carrier ⊆ J.carrier := (Icc_subset_Icc le_rfl hαb.le).trans hJ
    have hDA : D.carrier ⊆ A.carrier := Ioc_subset_Icc_self
    have hD : D.carrier ⊆ Ioo a b := fun s hs => ⟨hs.1,hs.2.trans_lt hαb⟩
    have hlevel (s : ℝ) (hs : s ∈ D.carrier) : t (F (s,x s)) = s := P.level s (hA (hDA hs)) _
    have hi : Causal.Restricted D A (fun s => F (s,x s)) t := by
      refine ⟨fun s hs => ?_,.inr ?_,.inl ⟨α,isGreatest_Ioc haα,?_⟩⟩
      · rw [hlevel s hs]
        exact hDA hs
      · rintro ⟨p,-,hp⟩
        have hl := tendsto_map'_iff.mpr (label_tendsto P (hDA.trans hA) hp)
        rw [map_coe_atBot_of_Ioo_subset (s := Ioc a α) (a := a) (fun s hs => hs.1)
          fun _ _ => ⟨α,haα,Ioo_subset_Ioc_self⟩] at hl
        exact hn ⟨_,hl⟩
      · rw [hlevel α ⟨haα,le_rfl⟩,A.ends_iff]
        exact .inr (isGreatest_Icc haα.le)
    obtain ⟨u,hu,_⟩ := amb.hit hA (R.graph_curve ha hb hx hD) hi (left_mem_Icc.mpr haα.le)
    exact u.property.1.ne' ((hlevel u.val u.property).symm.trans hu)
  · by_contra hn
    let D : Time.Domain := ⟨⟨Ico α b,ordConnected_Ico⟩,by
      obtain ⟨β,h₁,h₂⟩ := exists_between hαb
      exact ⟨α,⟨le_rfl,hαb⟩,β,⟨h₁.le,h₂⟩,h₁⟩⟩
    let A : Time.Domain := Time.Domain.closedInterval hαb
    have hA : A.carrier ⊆ J.carrier := (Icc_subset_Icc haα.le le_rfl).trans hJ
    have hDA : D.carrier ⊆ A.carrier := Ico_subset_Icc_self
    have hD : D.carrier ⊆ Ioo a b := fun s hs => ⟨haα.trans_le hs.1,hs.2⟩
    have hlevel (s : ℝ) (hs : s ∈ D.carrier) : t (F (s,x s)) = s := P.level s (hA (hDA hs)) _
    have hi : Causal.Restricted D A (fun s => F (s,x s)) t := by
      refine ⟨fun s hs => ?_,.inl ⟨α,isLeast_Ico hαb,?_⟩,.inr ?_⟩
      · rw [hlevel s hs]
        exact hDA hs
      · rw [hlevel α ⟨le_rfl,hαb⟩,A.ends_iff]
        exact .inl (isLeast_Icc hαb.le)
      · rintro ⟨p,-,hp⟩
        have hl := tendsto_map'_iff.mpr (label_tendsto P (hDA.trans hA) hp)
        rw [map_coe_atTop_of_Ioo_subset (s := Ico α b) (b := b) (fun s hs => hs.2)
          fun _ _ => ⟨α,hαb,Ioo_subset_Ico_self⟩] at hl
        exact hn ⟨_,hl⟩
    obtain ⟨u,hu,_⟩ := amb.hit hA (R.graph_curve ha hb hx hD) hi (right_mem_Icc.mpr hαb.le)
    exact u.property.2.ne ((hlevel u.val u.property).symm.trans hu)

end Represents

end Curvature.Showcase
