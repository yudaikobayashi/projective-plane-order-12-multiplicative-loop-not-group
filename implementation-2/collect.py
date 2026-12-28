# totals and completion test: python collect.py <result folder> <number of cases> <number of parts K>
import sys,os,re
d,nt,K=sys.argv[1],int(sys.argv[2]),int(sys.argv[3])
done=nodes=sols=bad=0;sec=w=0.0;br={};tot={};miss=[]
for i in range(nt):
    for r in range(K):
        fn=os.path.join(d,'c%03d_%03d.txt'%(i,r))
        m=re.match(r'case (\d+) part (\d+)/(\d+) branches (\d+) of (\d+) nodes (\d+) solutions (\d+) notplane (\d+) weighted (\S+) sec (\S+) DONE',open(fn).readline()) if os.path.exists(fn) else None
        if not m or (int(m[1]),int(m[2]),int(m[3]))!=(i,r,K): miss.append((i,r)); continue
        done+=1;br[i]=br.get(i,0)+int(m[4]);tot.setdefault(i,set()).add(int(m[5]));nodes+=int(m[6]);sols+=int(m[7]);bad+=int(m[8]);w+=float(m[9]);sec+=float(m[10])
full=[i for i in range(nt) if all((i,r) not in miss for r in range(K))] if len(miss)<nt*K else []
okb=all(len(tot[i])==1 and br[i]==next(iter(tot[i])) for i in full)
print(f'chunks {done}/{nt*K}  cases complete {len(full)}/{nt}  branch totals ok={okb}  nodes={nodes}  thread-hours={sec/3600:.2f}')
print(f'solutions={sols} notplane={bad} weighted={w:.4f}')
if miss: print('NOT COMPLETE; first missing',miss[0])
else: print('COMPLETE:', ('NO SOLUTION' if sols==0 else 'SOLUTIONS FOUND') if okb else 'INCONSISTENT')
