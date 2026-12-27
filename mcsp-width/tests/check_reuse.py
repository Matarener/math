def check(condition, label):
    if not condition:
        raise AssertionError(label)

def boolvar(i,n):
    """All assignments in one integer. Bit j is assignment j."""
    step = 1 << i
    mask = ((1<<step)-1)<<step
    width = 2*step
    while width < 1<<n:
        mask |= mask<<width
        width *= 2
    return mask

class Circuit:
    def __init__(self,n):
        self.n = n
        self.gates = []

    def add(self,x,y,t):
        g = self.n+len(self.gates)
        check(0 <= x < g and 0 <= y < g and 0<=t<16, ('gate',x,y,t))
        self.gates.append((x,y,t))
        return g

    def mux(self,b0,b1,when_zero,when_one):
        # A formula with two separate references to the same selector value.
        lo = self.add(b0,when_zero,2)
        hi = self.add(b1,when_one,8)
        return self.add(lo,hi,14)

    def truth(self):
        full = (1<<(1<<self.n))-1
        v = [boolvar(i,self.n) for i in range(self.n)]
        for i,j,t in self.gates:
            x,y = v[i],v[j]
            z = 0
            for b,w in enumerate((~x&~y,~x&y,x&~y,x&y)):
                if t>>b&1:
                    z |= w
            v.append(z&full)
        return v
